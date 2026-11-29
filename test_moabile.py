#!/usr/bin/env python3
"""Headless checks for moabile, driven by fake tools on PATH.

    python3 test_moabile.py

Covers what silently breaks against real hardware: the startup gate, device
discovery, per-panel isolation across two devices, the embedded pty terminal,
the file browser on both filesystems, and the preconditions frida needs.
"""

import ast
import asyncio
import base64
import contextlib
import gc
import gzip
import io
import json
import lzma
import os
import plistlib
import random
import re
import shlex
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import zipfile
from pathlib import Path
from typing import Any, TypeVar, cast
from unittest.mock import AsyncMock, MagicMock, PropertyMock, patch

from textual import events
from textual.geometry import Region, Size

TMP = Path(tempfile.mkdtemp())
os.environ["TMPDIR"] = str(TMP)
tempfile.tempdir = str(TMP)

# emulator-5554 is deliberately NOT rooted, so the no-root paths get exercised.
FAKE_ADB = f"""#!/usr/bin/env bash
serial=""
if [[ $1 == -s ]]; then serial=$2; shift 2; fi
echo "$*" >> "{TMP}/adb-log"
if [[ -f "{TMP}/hostile" && "$*" != devices ]]; then
  head -c 300 /dev/urandom; python3 -c "print('x'*200000)"; printf "no trailing newline"; exit 1
fi
# adb hands the whole line to the device's shell, which strips one round of
# quoting before anything runs — so a su'd script arrives here quoted and the
# patterns below match what the device would actually have seen.
flat="${{*//"'"/}}"
case "$flat" in
  "--version")                 echo "Android Debug Bridge version 1.0.41";;
  "devices")                   echo "List of devices attached"
                               [[ -f "{TMP}/gone" ]] && exit 0
                               [[ -f "{TMP}/locked" ]] && {{ echo -e "emulator-5554\\tunauthorized"; exit 0; }}
                               [[ -f "{TMP}/hostile" ]] && {{ echo -e "emulator-5554\\tdevice"; exit 0; }}
                               echo "List of devices attached"
                               echo -e "emulator-5554\\tdevice"
                               [[ -f "{TMP}/unplugged" ]] || echo -e "emulator-5556\\tdevice";;
  "shell getprop")             [[ -f "{TMP}/noprops" ]] && {{
                                 echo "error: device offline" >&2; exit 1; }}
                               echo "[ro.product.model]: [Pixel ${{serial: -1}} [/] [bold]]"
                               echo "[ro.product.device]: [emu64x]"
                               echo "[ro.build.version.release]: [13]"
                               echo "[ro.build.version.sdk]: [33]"
                               echo "[ro.product.cpu.abi]: [arm64-v8a]";;
  "shell su -c id")            [[ $serial == emulator-5556 ]] && echo "uid=0(root)" || echo "su: not found"
                               exit 0;;
  "shell su -c"*nohup*)        touch "{TMP}/frida-up";;
  "shell su -c kill"*)         rm -f "{TMP}/frida-up";;
  "shell pm list packages -3") [[ -f "{TMP}/nopkgs" ]] && exit 0
                               [[ -f "{TMP}/hostile-pkg" ]] && {{
                                 echo "package:../../../../tmp/escaped"
                                 echo "package:com.evil app"; echo "package:/etc/passwd"; }}
                               echo "package:com.target.app"; echo "package:com.other.app"
                               [[ -f "{TMP}/installed" ]] && echo "package:com.fresh.app"
                               exit 0;;
  "shell pm list packages")    # Without -3 the device answers with the system's
                               # own too, which is not what the sidebar asks for.
                               echo "package:com.android.settings"
                               echo "package:com.target.app"; exit 0;;
  "shell pm clear"*|"shell su -c pm clear"*)
                                echo "Success"; exit 0;;
  "shell pm path"*)            echo "package:/data/app/~~ab==/com.target.app-1/base.apk"
                               echo "package:/data/app/~~ab==/com.target.app-1/split_config.arm64.apk";;
  "install -r"*)               [[ -f "{TMP}/resigned" ]] && {{
                                 echo "adb: failed to install: Failure [INSTALL_FAILED_UPDATE_INCOMPATIBLE: signatures do not match newer version]"
                                 exit 1; }}
                               [[ -f "{TMP}/badapk" ]] && {{ echo "Failure [INSTALL_FAILED_INVALID_APK]"; exit 0; }}
                               touch "{TMP}/installed"; echo "Success";;
  "shell wm size")             echo "Physical size: 1080x2400";;
  "shell ls -pA"*|"shell su -c ls -pA"*)
                               [[ "$*" == *nowhere* ]] && {{ echo "ls: nowhere: No such file"; exit 1; }}
                               [[ -f "{TMP}/hostile-ls" ]] && {{
                                 echo "../"; echo "../../etc/"; echo "a/b.txt"; echo "."; }}
                               echo "Download/"; echo "Android/"; echo "note.txt";;
  "shell [ -f"*|"shell su -c [ -f"*)
                               [[ "$*" == *unreadable* ]] && exit 1
                               [[ "$*" == *"-r"* ]] && exit 0
                               [[ -f "{TMP}/server-there" ]] && echo 41943040; exit 0;;
  "shell test -d "*|"shell su -c test -d "*|"shell su -c 'test -d "*)
                               [[ "$*" == *Download* || "$*" == *Android* ]] && exit 0 || exit 1;;
  "shell test -e "*|"shell su -c test -e "*|"shell su -c 'test -e "*)
                               [[ "$*" == *existing* || "$*" == *clash* ]] && exit 0 || exit 1;;
  *"rm "*|*" mv "*)             echo "$*" >> "{TMP}/edits";;
  "push "*)                    # adb push is not root: the internal data
                               # directory refuses it, the way pull does below.
                               dst=${{@: -1}}
                               [[ $dst == /data/data/* ]] && {{
                                 echo "adb: error: failed to copy: Permission denied"
                                 exit 1; }}
                               echo "1 file pushed";;
  "pull "*)                    dst=${{@: -1}}; src=${{@: -2:1}}
                               [[ $src == /data/data/* ]] && {{ echo "adb: error: failed to stat: Permission denied"; exit 1; }}
                               [[ -d $dst ]] && dst="$dst/$(basename "$src")"
                               echo "pulled-from-$src" > "$dst"; echo "1 file pulled";;
  "exec-out su -c cat"*)       printf 'root-only-bytes\n%s' "${{flat##* }}";;
  "shell monkey"*)             echo "$*" >> "{TMP}/monkey"
                               [[ -f "{TMP}/nolauncher" ]] && {{
                                 echo "** No activities found to run, monkey aborted."
                                 exit 0; }}
                               touch "{TMP}/running-$serial";;
  "shell pidof com.target.app")
                               # Only the app that is actually installed and up:
                               # pidof answers nothing for anything else, which
                               # is how the panel tells the two apart.
                               [[ -f "{TMP}/running-$serial" ]] && echo 4242; exit 0;;
  "shell pidof"*)              exit 0;;
  "shell pgrep"*|"shell su -c pgrep"*)
                               [[ -f "{TMP}/frida-up" ]] && {{ echo 9001; exit 0; }} || exit 1;;
  *@model*)                    echo "@model";    echo "Google"; echo "Pixel"
                               echo "@timezone"; echo "Europe/Rome"
                               echo "@selinux";  echo "Enforcing"
                               echo "@kernel";  echo "5.10.0"
                               echo "@su";      echo "/system/xbin/su"
                               exit 0;;
  *@batt*)                     [[ -f "{TMP}/nostats" ]] && {{
                                 echo "error: closed" >&2; exit 1; }}
                               [[ -f "{TMP}/slow" ]] && sleep 3
                               echo "@batt";  echo "  level: 87"
                               echo "@load";  echo "0.42 0.31 0.28 1/900 1234"
                               echo "@mem";   echo "MemTotal:        4000000 kB"
                                              echo "MemAvailable:    1500000 kB"
                               echo "@ip"
                               [[ -f "{TMP}/noroute" ]] \
                                 || echo "192.168.1.0/24 dev wlan0 src 192.168.1.44"
                               echo "@frida"
                               # A device with no pgrep answers with a digit of
                               # its own, which is not a pid: see @frida below.
                               if [[ -f "{TMP}/nopgrep" ]]
                                 then echo "sh: 1: pgrep: not found"
                                 elif [[ -f "{TMP}/frida-up" ]]; then echo 9001
                               fi
                               [[ "$*" == *"@pid"* ]] && {{ echo "@pid"; echo "4242"; }}
                               # A shell exits with its last command's status,
                               # and this batch ends in pgrep, or in pidof where
                               # an app is selected: both exit 1 having matched
                               # nothing, which is not the device going away.
                               if [[ "$*" == *"@pid"* ]]
                                 then [[ -f "{TMP}/running-$serial" ]]; exit $?
                               fi
                               [[ -f "{TMP}/nopgrep" ]] && exit 127
                               [[ -f "{TMP}/frida-up" ]]; exit $?;;
  "logcat"*)                   echo "D/App( 42): running"; sleep 30;;
  *)                           exit 0;;
esac
"""

bindir = TMP / "bin"
bindir.mkdir()
IOS_UDID = "00008030001122334455667788AABBCC"


def fake(name: str, body: str) -> None:
    (bindir / name).write_text(f"#!/usr/bin/env bash\n{body}\n")
    (bindir / name).chmod(0o755)


(bindir / "adb").write_text(FAKE_ADB)
(bindir / "adb").chmod(0o755)
# A real frida wheel can print a warning first, and sh() folds stderr in.
fake("frida", 'echo "DeprecationWarning: whatever" >&2; echo "16.5.9"')
# objection has no --version: it is a click program, and the number is behind
# a subcommand. Asked for the option it answers the way click does.
fake("objection", '''case "$1" in
  version)      echo "objection: 1.11.0";;
  --version|-V) echo "Error: No such option: $1" >&2; exit 2;;
  *)            echo "objection: 1.11.0";;
esac''')
# A real frida-server is tens of megabytes; the app rejects anything smaller,
# so the fake has to produce a believable one. Touch TMP/tiny for the
# truncated-download case.
CURL = (
    f'echo "$*" >> "{TMP}/curl-log"\n'
    # codeshare pages: canned HTML, or a refused connection with TMP/netdown.
    f'case "$*" in\n'
    f'  *--version*) echo "curl 8.5.0 (x86_64-pc-linux-gnu) libcurl/8.5.0"; exit 0;;\n'
    f'  *codeshare*)\n'
    f'    [[ -f "{TMP}/netslow" ]] && sleep 2\n'
    f'    [[ -f "{TMP}/netdown" ]] && {{ echo "curl: (7) Failed to connect to codeshare.frida.re" >&2; exit 7; }}\n'
    f'    case "$*" in\n'
    f'      *search*) [[ -f "{TMP}/nohits" ]] && {{ cat "{TMP}/nohits.html"; exit 0; }}\n'
    f'                cat "{TMP}/search.html";;\n'
    f'      *)        cat "{TMP}/browse.html";;\n'
    f'    esac\n'
    f'    exit 0;;\n'
    f'esac\n'
    f'[[ -f "{TMP}/tiny" ]] && {{ printf "TRUNCATED"; exit 0; }}\n'
    # the ios build ships as a package, not a bare binary
    f'case "$*" in *.deb) cat "{TMP}/frida.deb"; exit 0;; esac\n'
    'printf "FAKE-FRIDA-SERVER-PAYLOAD"\n'
    'dd if=/dev/zero bs=1024 count=1200 2>/dev/null | tr "\\0" "F"'
)


def ar_member(name: str, blob: bytes) -> bytes:
    """One member of an ar archive: a fixed-width header, then the bytes."""
    head = f"{name:<16}{'0':<12}{'0':<6}{'0':<6}{'100644':<8}{len(blob):<10}"
    return head.encode() + b"`\n" + blob + (b"\n" if len(blob) % 2 else b"")


def make_deb(path: Path) -> None:
    """A real .deb: an ar archive whose data member is a tar of the two files.

    Random payload on purpose — the app rejects a download too small to be a
    build, and anything repetitive would compress under that floor.
    """
    inner = io.BytesIO()
    with tarfile.open(fileobj=inner, mode="w:gz") as tar:
        for name in ("./var/jb/usr/sbin/frida-server",
                     "./var/jb/usr/lib/frida/frida-agent.dylib"):
            blob = b"FAKE-FRIDA-PAYLOAD" + os.urandom(700_000)
            info = tarfile.TarInfo(name)
            info.size, info.mode = len(blob), 0o755
            tar.addfile(info, io.BytesIO(blob))
    data = inner.getvalue()
    path.write_bytes(b"!<arch>\n" + ar_member("debian-binary", b"2.0\n")
                     + ar_member("data.tar.gz", data))
    assert path.stat().st_size > 1_000_000, path.stat().st_size


make_deb(TMP / "frida.deb")


# codeshare.frida.re markup, copied from the real pages: the parser reads the
# slug out of the URL, the likes out of the icon line, and the pager out of the
# ?page= links, so a fake missing any of those would prove nothing.
def article(owner: str, slug: str, title: str, likes: str, about: str) -> str:
    return f"""
        <article>
          <h2><a href="https://codeshare.frida.re/@{owner}/{slug}/">{title}</a></h2>
          <h3>
            <i class="fa fa-thumbs-o-up" aria-hidden="true"></i> {likes} | <i class="fa fa-eye" aria-hidden="true"></i> 27K
          </h3>
          <h4>Uploaded by: <a href="/@{owner}/">@{owner}</a></h4>
          <p>{about}</p>
          <ul class="actions">
            <li><a href="https://codeshare.frida.re/@{owner}/{slug}/" class="button">Project Page</a></li>
          </ul>
        </article>"""


PAGER = "".join(f'<li><a href="?page={n}">{n}</a></li>' for n in (2, 3, 4))
(TMP / "browse.html").write_text(
    "<div>"
    + article("oleavr", "ios-jailbreak-detection-bypass",
              "ios-jailbreak-detection-bypass", "31", "Bypass jailbreak checks")
    + article("ub3rsick", "rootbeer-root-detection-bypass",
              "RootBeer root detection bypass", "12", "rootbeer library bypass")
    + article("dzonerzy", "fridantiroot", "fridantiroot", "54", "Android antiroot checks bypass")
    + f'</div><ul class="pagination">{PAGER}</ul>'
)
# What codeshare actually answers with when nothing matches: an <article> that
# holds a message and no project link at all.
(TMP / "nohits.html").write_text(
    '<div><article><h3>No results found for "zzqqxx7"</h3>'
    '<p>Try a different search term or <a href="/browse">browse all projects</a>.</p>'
    "</article></div>"
)
# 15 hits, so they do not fit one page of the browser and have to be cut.
(TMP / "search.html").write_text(
    "<div>" + "".join(article("rootbeer", f"hit-{n}", f"hit {n}", str(n), f"rootbeer hit {n}")
                      for n in range(1, 16)) + "</div>"
)
# ---------------------------------------------------------------- the iPhone
# usbmux for what needs no cooperation from the phone, ssh for the rest. The
# ssh fake answers the scripts moabile actually sends, so the whole iOS side is
# exercised without a device: the last argument is the remote command.
_FAKE_TARGET_PLIST_B64 = base64.b64encode(
    plistlib.dumps(
        {
            "CFBundleIdentifier": "com.target.ios",
            "MCMMetadataIdentifier": "com.target.ios",
        },
        fmt=plistlib.FMT_BINARY,
    )
).decode()


def _fake_plist_out(mapping: dict[str, dict[str, str]]) -> str:
    parts: list[str] = []
    for path, payload in mapping.items():
        b64 = base64.b64encode(plistlib.dumps(payload, fmt=plistlib.FMT_BINARY)).decode()
        parts.append(f"@plist {path}\n{b64}\n@endplist\n")
    return "".join(parts)


FAKE_SSH = f"""#!/usr/bin/env bash
# The socket -M would create and the rest ride: "$*" as one string, since
# ${{*#pattern}} strips the pattern from every argument separately.
args="$*"; sock=""
[[ $args == *ControlPath=* ]] && {{ sock="${{args#*ControlPath=}}"; sock="${{sock%% *}}"; }}
case "$*" in
  --version)    echo "unknown option -- -" >&2
                echo "usage: ssh [-46AaCfGgKkMNnqsTtVvXxYy] [-B bind_interface]" >&2
                exit 255;;
  -V)           echo "OpenSSH_9.6p1, OpenSSL 3.0.11"; exit 0;;
  *"-O check")  [[ -f "{TMP}/ssh-master" ]] \
                  && kill -0 "$(cat "{TMP}/ssh-master")" 2>/dev/null && exit 0
                exit 1;;
  *"-O exit")   rm -f "{TMP}/ssh-master" ${{sock:+"$sock"}}; exit 0;;
  *"-M -N")     # The real one refuses a socket that is already there and drops
                # to an unmultiplexed connection nothing else can ride.
                [[ -e "$sock" ]] && {{
                  echo "ControlSocket $sock already exists, disabling multiplexing"
                  exit 1
                }}
                want=alpine
                [[ -f "{TMP}/ios-pw-changed" ]] && want=not-alpine
                silent=-s; [[ -f "{TMP}/ios-echo-on" ]] && silent=-r
                printf "(mobile@localhost) Password for mobile@fake-iPhone: "
                read -r $silent pw
                if [[ $pw == $want ]]; then
                  echo $$ > "{TMP}/ssh-master"
                  # And it leaves that socket behind when it is killed rather
                  # than asked to close, which is what has to be cleared.
                  : > "$sock"; exec tail -f "{TMP}/ssh-master"
                fi
                [[ -f "{TMP}/ios-quiet-refusal" ]] && exit 1
                echo; echo "Permission denied, please try again."
                printf "(mobile@localhost) Password for mobile@fake-iPhone: "
                read -r $silent pw; exit 1;;
esac
[[ -f "{TMP}/ssh-master" ]] || {{ echo "ssh: no master" >&2; exit 255; }}
script="${{@: -1}}"
echo "$*" >> "{TMP}/ssh-log"
# Every command the panel sends starts with the PATH export a non-interactive
# ssh does not give it. Stripped so the cases below match the command itself,
# and remembered: this phone is a rootless jailbreak, whose grep and open live
# under /var/jb and are not there at all without it.
onpath=0
case "$script" in "export PATH="*) onpath=1; script="${{script#*;}}";; esac
case "$script" in
  "sudo -S -p '' sh -c "*)
                      read -r pw
                      [[ -f "{TMP}/ios-nosudo" || $pw != alpine ]] \
                        && {{ echo "sudo: incorrect password" >&2; exit 1; }}
                      eval "set -- ${{script#*sh -c }}"; script=$1
                      # sudo hands its own secure_path to the shell it starts,
                      # so the export is inside the quoting as well as outside.
                      case "$script" in
                        "export PATH="*) script="${{script#*;}}";;
                        *) onpath=0;;
                      esac;;
esac
case "$script" in
  *@load*)              poll=$(( $(cat "{TMP}/ios-poll" 2>/dev/null || echo 0) + 1 ))
                        echo $poll > "{TMP}/ios-poll"
                        # On the even polls the address errors arrive while the
                        # load section is still open: ssh folds the far end's
                        # stderr in wherever it lands, not where it belongs.
                        [[ -f "{TMP}/ios-noipcmd" ]] && (( poll % 2 == 0 )) && {{
                          echo "sh: ifconfig: not found" >&2; }}
                        # A phone whose sysctl is not on the ssh PATH — every
                        # rootless jailbreak, until the poll started saying so.
                        [[ -f "{TMP}/ios-nopath" ]] && {{
                          echo "sh: sysctl: not found" >&2; exit 127; }}
                        echo "@load";  echo "{{ 0.55 0.40 0.31 }}"
                        echo "@mem";   echo "4294967296"
                        echo "Mach Virtual Memory Statistics: (page size of 16384 bytes)"
                        echo "Pages free:                          65536."
                        echo "Pages inactive:                       1024."
                        echo "@ip"
                        # Only if the batch asked: once the panel has been told
                        # the phone has none of the four it stops sending them,
                        # and a fake that answers anyway hides that.
                        if [[ "$script" != *ipconfig* ]]
                          then :
                        # No ipconfig and no wifi: an empty section, which is
                        # an answer — the phone has no address.
                          elif [[ -f "{TMP}/ios-noipcmd" ]]
                          then # None of them on the phone, and on the odd polls
                               # that is what this section says. On the even ones
                               # it says nothing and the errors came out above.
                               if (( poll % 2 == 1 )); then
                                 echo "sh: ipconfig: not found" >&2
                                 echo "sh: ifconfig: not found" >&2
                                 echo "sh: scutil: not found" >&2
                               fi
                          elif [[ -f "{TMP}/ios-scutil" ]]
                          then echo "   address : 10.1.2.3"
                          elif [[ -f "{TMP}/ios-ifconfig" ]]
                          then # What ifconfig -a prints when ipconfig is not
                               # there: tabs, the loopback first, inet6 beside
                               # the address that is wanted.
                               printf '\tinet 127.0.0.1 netmask 0xff000000\n'
                               printf '\tinet6 fe80::1 prefixlen 64\n'
                               printf '\tinet 10.0.0.5 netmask 0xffffff00 broadcast 10.0.0.255\n'
                          elif [[ ! -f "{TMP}/ios-noip" ]]
                          then echo "192.168.1.77"
                        fi
                        echo "@ps"
                        echo "    1 /sbin/launchd"
                        [[ -f "{TMP}/ios-frida" ]] && echo " 9101 /usr/sbin/frida-server"
                        [[ -f "{TMP}/ios-running" ]] && echo " 4321 /var/containers/Bundle/Application/AA-BB/Target.app/Target"
                        exit 0;;
  *@kernel*)            echo "@kernel";     echo "Darwin iPhone 21.6.0 arm64"
                        echo "@uptime";     echo "12:00 up 3 days"
                        echo "@storage";    echo "/dev/disk0s1s1  59G  22G  37G  38% /"
                        echo "@net"
                        [[ -f "{TMP}/ios-noipcmd" ]] \
                          && echo "sh: ipconfig: not found" >&2 \
                          || echo "192.168.1.77"
                        echo "@jailbreak";  echo "/Applications/Sileo.app"
                        echo "@dpkg";       echo "/usr/bin/dpkg"
                        echo "@ps"
                        echo "    1 /sbin/launchd"
                        echo "  312 /usr/libexec/backboardd"
                        [[ -f "{TMP}/ios-frida" ]] && echo " 9101 /usr/sbin/frida-server"
                        exit 0;;
  id*)                  echo "uid=0(root) gid=0(wheel)"
                        [[ -f "{TMP}/rootless" ]] && echo "@rootless"; exit 0;;
  "tar cf - -C "*)      rest=${{script#tar cf - -C }}
                        parent=${{rest%% *}}; name=${{rest#* }}
                        [[ "$parent" == *nowhere* ]] && {{ echo "tar: nowhere" >&2; exit 1; }}
                        staging=$(mktemp -d)
                        case "$name" in
                          *.app) mkdir -p "$staging/$name"
                                 echo "fake-macho"    > "$staging/$name/Target"
                                 echo "plist"         > "$staging/$name/Info.plist";;
                          *)     echo "pulled-from-$parent/$name" > "$staging/$name";;
                        esac
                        tar cf - -C "$staging" "$name"
                        rm -rf "$staging"; exit 0;;
  *"for f in "*)         (( onpath )) || {{ echo "sh: base64: not found" >&2; exit 127; }}
                        paths=${{script#*for f in }}
                        paths=${{paths%%; do printf*}}
                        eval "set -- $paths"
                        for p in "$@"; do
                          printf '@plist %s\n' "$p"
                          case "$p" in
                            *Target.app/Info.plist|*CC-DD/*)
                              printf '%s\n' "{_FAKE_TARGET_PLIST_B64}";;
                          esac
                          printf '@endplist\n'
                        done
                        exit 0;;
  "ls -pA"*)            [[ "$script" == *nowhere* ]] && {{ echo "ls: nowhere"; exit 1; }}
                        echo "Media/"; echo "Library/"; echo "note-ios.txt"; exit 0;;
  "test -d "*)          [[ "$script" == *Media* || "$script" == *Library* ]] && exit 0 || exit 1;;
  "test -e "*)          [[ "$script" == *existing* || "$script" == *clash* ]] && exit 0 || exit 1;;
  "if ["*|"rm -f"*|"rm -rf"*|"mv "*)
                        echo "$script" >> "{TMP}/ios-edits"; exit 0;;
  "["*frida-agent*)     [[ -f "{TMP}/ios-agent-there" ]] && exit 0; exit 1;;
  "["*frida-server*)    [[ -f "{TMP}/ios-server-there" ]] && echo 20971520; exit 0;;
  *"frida-server --version")
                        cat "{TMP}/ios-frida-version" 2>/dev/null || echo "16.5.9"; exit 0;;
  chmod*)               exit 0;;
  *nohup*frida-server*) touch "{TMP}/ios-frida"; exit 0;;
  "kill -9"*)           rm -f "{TMP}/ios-frida"; exit 0;;
  *"ps -A -o pid,comm"*)
                        [[ -f "{TMP}/ios-noprocps" ]] && {{
                          echo "sh: 1: ps: not found" >&2; exit 127; }}
                        echo "    1 /sbin/launchd"
                        [[ -f "{TMP}/ios-frida" ]] && echo " 9101 /usr/sbin/frida-server"
                        [[ -f "{TMP}/ios-running" ]] \
                          && echo " 4321 /var/containers/Bundle/Application/AA-BB/Target.app/Target"
                        # The helper an app ships beside it: a pid for a name
                        # matched anywhere in the line, and the wrong one.
                        echo " 4322 /var/containers/Bundle/Application/AA-BB/Target.app/TargetHelper"
                        exit 0;;
  "grep -"*"metadata.plist"*)
                        (( onpath )) || {{ echo "sh: grep: not found" >&2; exit 127; }}
                        echo "/var/mobile/Containers/Data/Application/CC-DD/.com.apple.mobile_container_manager.metadata.plist"
                        exit 0;;
  "grep -"*)            (( onpath )) || {{ echo "sh: grep: not found" >&2; exit 127; }}
                        # A phone with no grep at all, saying nothing: the
                        # 2>/dev/null the panel sends takes the shell's own
                        # "not found" with the glob noise it is there for, so
                        # the status is all that is left of it.
                        [[ -f "{TMP}/ios-nogrep" ]] && exit 127
                        [[ -f "{TMP}/ios-nobundle" ]] && exit 1
                        echo "/var/containers/Bundle/Application/AA-BB/Target.app/Info.plist"
                        exit 0;;
  open*)                (( onpath )) || {{ echo "sh: open: not found" >&2; exit 127; }}
                        [[ -f "{TMP}/ios-noopen" ]] && {{
                          echo "sh: open: command not found" >&2; exit 127; }}
                        # Refused with nothing to say, which is the half that
                        # used to be swallowed for having no output.
                        [[ -f "{TMP}/ios-open-mute" ]] && exit 3
                        # No open, and no words for it either: some shells put
                        # that message somewhere this end never sees, and 127
                        # is all that is left of it.
                        [[ -f "{TMP}/ios-open-gone" ]] && exit 127
                        # A phone that keeps open where mobile cannot reach it.
                        [[ -f "{TMP}/ios-open-needs-root" && "$args" != *sudo* ]] && {{
                          echo "open: Operation not permitted" >&2; exit 1; }}
                        echo "$script" >> "{TMP}/ios-open"; touch "{TMP}/ios-running"; exit 0;;
  *"ioscpyd"*|*"ioscpyhook"*|*"com.ioscpy.device"*)
                        [[ -f "{TMP}/ios-no-ioscpy" ]] && exit 1; exit 0;;
  *)                    exit 0;;
esac
"""
# scp of an .app is a directory copy: the repack has to find a bundle there.
FAKE_SCP = f"""#!/usr/bin/env bash
echo "$*" >> "{TMP}/scp-log"
dst="${{@: -1}}"; src="${{@: -2:1}}"
case "$dst" in
  *@*:/var/mobile/*) echo "$*" >> "{TMP}/scp-staged"; exit 0;;
  mobile@*:*)        echo "scp: $dst: Permission denied" >&2; exit 1;;
  *@*:*)             exit 0;;           # host -> phone as root: nothing to fake
esac
src="${{src#*:}}"
case "$src" in
  *.app) app="$dst/$(basename "$src")"; mkdir -p "$app"
         echo "fake-macho" > "$app/Target"; echo "plist" > "$app/Info.plist";;
  *)     name="${{src##*/}}"; [[ -d $dst ]] && dst="$dst/$name"
         echo "pulled-from-$src" > "$dst";;
esac
echo "1 file copied"
"""
(bindir / "ssh").write_text(FAKE_SSH)
(bindir / "ssh").chmod(0o755)
(bindir / "scp").write_text(FAKE_SCP)
(bindir / "scp").chmod(0o755)
fake("iproxy", f'''case "$*" in
  --version) echo "iproxy 2.0.2"; exit 0;;
  --help)    echo "Usage: iproxy [OPTIONS] LOCAL_PORT:DEVICE_PORT"
             echo "  -u, --udid UDID"; exit 0;;
esac
echo "$*" >> "{TMP}/iproxy-log"
[[ -f "{TMP}/iproxy-dies" ]] && exit 1
# Binds the port the way the real one does: that bind is the signal the app
# waits on to call the tunnel up, and a fake that only sleeps let it wait out
# the whole deadline every time. exec, so terminating the tunnel reaches the
# listener rather than leaving it orphaned behind the shell. Real ports, so
# two copies of this suite cannot run at once — the second one finds 2222
# taken and the test that pins it to IOS_SSH_PORT fails.
port="${{1%%:*}}"
exec python3 -c "
import os, socket, sys, time
s = socket.socket()
s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
# A second of trying, because the run before this one may still be letting the
# port go: its listener is killed with the app and the kernel takes a moment
# over it. Inside the three seconds the app waits for the bind, so a port that
# is genuinely somebody else's still comes back as an iproxy that exited.
for attempt in range(10):
    try:
        s.bind(('127.0.0.1', int(sys.argv[1])))
        break
    except OSError:
        time.sleep(0.1)
else:
    sys.exit(1)
s.listen(8)
# Goes when whatever started it goes. A suite that aborts part way through
# would otherwise leave this holding the port, and the next run would find
# 2222 taken and fail somewhere that says nothing about why.
parent = os.getppid()
while os.getppid() == parent:
    time.sleep(0.05)
" "$port"''')
fake("idevice_id", f'''case "$*" in
  --version) echo "idevice_id 1.3.0"; exit 0;;
  -l)        [[ -f "{TMP}/ios" ]] && echo "{IOS_UDID}"; exit 0;;
esac''')
fake("ideviceinfo", f'''case "$*" in
  --version)                 echo "ideviceinfo 1.3.0"; exit 0;;
  *BatteryCurrentCapacity*)  echo batt >> "{TMP}/battery-log"; echo 77; exit 0;;
esac
[[ -f "{TMP}/ios-untrusted" ]] && {{ echo "ERROR: Could not connect: pairing" >&2; exit 1; }}
echo "DeviceName: Test iPhone [/] [bold]"
echo "ProductType: iPhone14,2"
echo "ProductVersion: 16.7.2"
echo "BuildVersion: 20H115"
echo "CPUArchitecture: arm64e"
echo "SerialNumber: F2LX0000001"
echo "WiFiAddress: 0a:bb:0c:dd:ee:ff"''')
fake("ideviceinstaller", f'''case "$*" in
  --version) echo "ideviceinstaller 1.1.1"; exit 0;;
  --help)    echo "Usage: ideviceinstaller COMMAND [OPTIONS]"
             echo "  list          list apps"
             echo "  install PATH  install an ipa"; exit 0;;
esac
echo "$*" >> "{TMP}/installer-log"
case "$*" in
  *list*|*" -l"*)
             [[ -f "{TMP}/ios-noapps" ]] && exit 0
             # With --attribute the columns are the ones asked for, and the
             # first line printed is their names. Without it, three fixed ones.
             if [[ "$*" == *CFBundleExecutable* ]]
               then echo "CFBundleIdentifier, CFBundleDisplayName, CFBundleExecutable, Path"
                    echo "com.target.ios, \\"My Target App\\", \\"Target\\", \\"/var/containers/Bundle/Application/AA-BB/Target.app\\""
               else echo "CFBundleIdentifier, CFBundleVersion, CFBundleDisplayName"
                    echo "com.target.ios, \\"1.0\\", \\"My Target App\\""
             fi
             # Only with every type asked for, exactly like the real one: plain
             # `list` is the user's own apps and nothing else.
             [[ "$*" == *--all* || "$*" == *list_all* ]] && {{
               echo "com.apple.mobilesafari, \\"Safari\\", \\"MobileSafari\\", \\"/Applications/MobileSafari.app\\""
               echo "com.apple.Maps, \\"Maps\\", \\"Maps\\", \\"/Applications/Maps.app\\""
               [[ -f "{TMP}/ios-trollstore" ]] && echo "com.opa334.TrollStore, \\"TrollStore\\", \\"TrollStore\\", \\"/var/containers/Bundle/Application/TS-TS/TrollStore.app\\""; }}
             exit 0;;
  *install*) [[ -f "{TMP}/badipa" ]] && {{ echo "ERROR: APIInternalError"; exit 0; }}
             [[ -f "{TMP}/unsigned" ]] && {{
               echo "ERROR: could not locate iTunesMetadata.plist in archive"
               echo "ERROR: ApplicationVerificationFailed"; exit 1; }}
             echo "Install: Complete"; exit 0;;
esac''')
fake("idevicesyslog", f'''case "$*" in
  --version) echo "idevicesyslog 1.3.0"; exit 0;;
  --help)    echo "Usage: idevicesyslog [OPTIONS]"; echo "  -p, --process PROCESS"; exit 0;;
esac
echo "$*" >> "{TMP}/syslog-log"
# The pid the process table reports for the app, and a line from another
# process: -p is a name filter, so both arrive whatever it was given.
if [[ -f "{TMP}/ios-syslog-noise" ]]
  then for i in $(seq 1 400); do
         echo "Aug 27 12:00:02 iPhone otherd(Foo)[62] <Notice>: noise $i"
       done
  else echo "Aug 27 12:00:00 iPhone Target(UIKit)[4321] <Notice>: running"
       echo "Aug 27 12:00:01 iPhone SpringBoard(FrontBoard)[62] <Notice>: not the app"
fi
sleep 30''')
# frida-ps is asked for nothing now that the app list has one source, but the
# gate still checks frida-tools and the fake has to answer --version.
fake("frida-ps", f'''[[ "$*" == "--version" ]] && {{ echo "16.5.9"; exit 0; }}
echo "$*" >> "{TMP}/frida-ps-log"
[[ -f "{TMP}/ios-frida" ]] || {{ echo "Failed to enumerate applications" >&2; exit 1; }}
echo "  PID  Name          Identifier"
echo "-----  ------------  ----------------------"
[[ -f "{TMP}/ios-running" ]] && echo " 4600  My Target App  com.target.ios"
echo " 4311  Safari         com.apple.mobilesafari"
[[ "$*" == *-ai* ]] && {{
  [[ -f "{TMP}/ios-running" ]] || echo "    -  My Target App  com.target.ios"
  echo "    -  Maps           com.apple.Maps"
}}
exit 0''')
fake("ip", f'''[[ "$*" == "neigh show" ]] || exit 1
echo "$*" >> "{TMP}/arp-log"
[[ -f "{TMP}/no-arp" ]] && exit 0
# macOS arp drops the leading zero of an octet; lockdownd never does.
echo "10.9.9.9 dev wlan0 lladdr a:bb:c:dd:ee:ff REACHABLE"
exit 0''')
fake("curl", CURL)
# The gate asks for a version; the download pipes a body through it.
fake("xz", '[[ "$*" == "--version" ]] && { echo "xz 5.4"; exit 0; }\ncat')
for _clip in ("pbcopy", "wl-copy", "xclip", "xsel"):
    fake(_clip, "cat >/dev/null")
os.environ["PATH"] = f"{bindir}:{os.environ['PATH']}"
os.environ["HOME"] = str(TMP)          # must precede the import: CACHE/CONFIG are module-level
os.environ.pop("XDG_CONFIG_HOME", None)
os.environ.pop("XDG_CACHE_HOME", None)
os.environ.pop("DISPLAY", None)
os.environ.pop("WAYLAND_DISPLAY", None)
# What the directory this was started from held, and then out of it. A panel
# opens the file picker on the working directory, so e and s together — save
# the app, here — write an apk wherever the suite happens to be standing, and
# that used to be the checkout. Run from the temporary directory instead, and
# check the other one at the end.
STARTED_IN = Path.cwd()
WAS_THERE = {p.name for p in STARTED_IN.iterdir()}
os.chdir(TMP)

from rich.console import Console
from textual.app import App
from textual.color import Color
from textual.content import Content
from textual.markup import MarkupError
from textual.widgets import Input, Label, ListView, RichLog, Static
from textual.widgets._footer import FooterKey

import moabile


async def on_screen(pilot, app, cls, tries=80) -> bool:
    """Wait for a screen of this type to be up *and* composed.

    settle() alone returns on the frame the screen is pushed, which is one
    frame before its own compose() has run — so every test reaching for a
    widget by id on the next line was racing the mount. pilot.pause() waits
    for exactly that. This is what made the password screen fail one run in
    three with "No nodes match '#answer'".
    """
    if not await settle(pilot, lambda: isinstance(app.screen, cls), tries):
        return False
    await pilot.pause()
    return True


async def settle(pilot, predicate, tries=80):
    for _ in range(tries):
        await pilot.pause(0.05)
        if predicate():
            return True
    return False


def select(lv: ListView, value: str) -> None:
    lv.index = [getattr(n, "value", None) for n in lv._nodes].index(value)
    lv.action_select_cursor()


async def confirm(pilot, app, answer: str = "y") -> None:
    """Answer the yes/no screen that every destructive step puts up."""
    assert await on_screen(pilot, app, moabile.ConfirmScreen), app.screen
    await pilot.press(answer)


def _stats(panel) -> str:
    return str(panel.query_one(f"#stats-{panel.uid}").render())


def log_text(panel) -> str:
    """Everything the panel's log holds, as one string with the wrap taken out.

    RichLog stores rows already wrapped to the panel's width, so a message
    wider than that arrives split — and every assert on a phrase longer than
    a few words was passing only because of where the wrap happened to fall.
    The padding a row was written with stays: the log's columns are something
    these checks read too. Only the wrap's own trailing space goes, and the
    rows join with one space, so a message reads as the one thing it was.
    """
    rows = [strip.text.rstrip() for strip in panel.query_one(f"#log-{panel.uid}", RichLog).lines]
    return " ".join(rows)


def stream_text(panel, name: str | None = None) -> str:
    """Text inside a panel's tabbed StreamPane (or empty string if absent)."""
    sp = panel.stream_panes.get(name) if name is not None else panel.active_stream_pane()
    if sp is None:
        return ""
    with contextlib.suppress(moabile.NoMatches):
        rows = [strip.text.rstrip() for strip in sp.log_view.lines]
        return " ".join(rows)
    return ""


def term_text(panel) -> str:
    return str(panel.term.render())


def test_controlling_terminal() -> None:
    """A program on a pty gets it as its controlling terminal, not just stdin.

    ssh reads a password from /dev/tty and from nowhere else, and /dev/tty
    exists only for a process that has claimed one. setsid alone does not:
    without the ioctl the ssh master never saw a prompt to answer and sat
    there until it timed out, while the shell in the terminal pane worked
    fine — a shell reopens the terminal itself and papers over the missing
    claim, which is why only ssh noticed.
    """
    probe = ("import os,sys\n"
             "try:\n"
             "    os.close(os.open('/dev/tty', os.O_RDWR)); sys.stdout.write('HAVE')\n"
             "except OSError:\n"
             "    sys.stdout.write('NONE')\n")
    proc, fd = moabile.spawn_on_pty([sys.executable, "-c", probe])
    proc.wait(timeout=10)
    time.sleep(0.2)
    os.set_blocking(fd, False)
    try:
        said = os.read(fd, 4096).decode(errors="replace")
    except OSError:
        said = ""
    os.close(fd)
    assert "HAVE" in said, f"the child was given no controlling terminal: {said!r}"
    print("PASS a program spawned on a pty gets it as its controlling terminal")


async def test_logo_only_where_it_fits() -> None:
    """Shown on a terminal with room for it, skipped on one without.

    Half of a logo is worse than none, and it sits in front of the screen that
    says which tools are missing — so on a small terminal it does not appear.
    """
    big = moabile.MOABile()
    async with big.run_test(size=(moabile.LOGO_COLS + 8, moabile.LOGO_ROWS + 8)) as pilot:
        assert await settle(pilot, lambda: isinstance(big.screen, moabile.LogoScreen)), big.screen
        # It leaves on its own: a keypress to get past a logo, on every launch,
        # is a toll. Pressing one only hurries it.
        assert await settle(pilot, lambda: isinstance(big.screen, moabile.DepsScreen),
                            tries=200), big.screen
        await pilot.press("q")

    small = moabile.MOABile()
    async with small.run_test(size=(20, 6)) as pilot:
        assert await settle(pilot, lambda: isinstance(small.screen, moabile.DepsScreen)), \
            small.screen
        assert not any(isinstance(screen, moabile.LogoScreen)
                       for screen in small.screen_stack), "a logo with its head cut off"
        await pilot.press("q")
    print("PASS the logo is shown where it fits and skipped where it does not")


async def test_hostile_device() -> None:
    """Everything the device says is garbage: binary, enormous, truncated, failing."""
    (TMP / "hostile").touch()
    try:
        app = moabile.MOABile()
        async with app.run_test() as pilot:
            assert await on_screen(pilot, app, moabile.DepsScreen)
            await pilot.press("enter")
            assert await settle(pilot, lambda: bool(app.panels), tries=200), "no panel opened"
            panel = app.panels[0]
            for _ in range(3):
                await panel.refresh_stats()
            await pilot.press("t")           # a shell on a device answering garbage
            await pilot.pause(0.3)
            panel.term.stop()
            await pilot.press("l")
            await pilot.pause(0.2)
            await pilot.press("l")
            await pilot.press("f")
            await pilot.pause(0.4)
            assert app.panels, "the panel died on garbage output"
            assert "pid" not in log_text(panel).split("still running")[-1][:4], \
                log_text(panel)[-80:]
    finally:
        (TMP / "hostile").unlink()
    print("PASS a device answering only garbage does not take the app down")


async def test_vanishing() -> None:
    """A device unplugged while something of its own is still in flight.

    A modal answered after the panel is gone, a tool spawn that lands a frame
    late, a tool stopped inside that same frame, and a fetch that outlives the
    screen that started it. All of them are one shape: something resumes and
    reaches for a widget that is no longer there. run_test re-raises whatever a
    worker threw, so reaching the end of this is the result.
    """
    (TMP / "frida-up").touch()               # so s finds a server and gets that far
    app = moabile.MOABile()
    try:
        async with app.run_test() as pilot:
            assert await on_screen(pilot, app, moabile.DepsScreen)
            await pilot.press("enter")
            assert await settle(pilot, lambda: bool(app.panels), tries=200), "no panel"
            await app.toggle_panel("emulator-5556")          # the rooted one
            panel = app.panel("emulator-5556")
            assert panel is not None, app.panels
            panel.package = "com.target.app"
            panel.focus()
            await pilot.pause()

            # s asks for the frida arguments, and the cable comes out while the
            # question is up: the answer arrives for a panel with no pane left
            # to run anything in.
            await pilot.press("s")
            assert await on_screen(pilot, app, moabile.FridaArgsScreen), app.screen
            pane = panel.term
            await panel.shutdown()
            await panel.remove()
            await pilot.press("enter")
            await pilot.pause(0.6)
            assert not pane.running, "frida started in a panel that was gone"

            # The spawn is deferred a frame. Stopped inside that frame — which
            # is what an unplug does — there is nothing left to start.
            live = app.panels[0]
            pane = live.term
            pane.start(["sh", "-c", "sleep 31"])
            pane.stop()
            await pilot.pause(0.4)
            assert pane.proc is None and not pane.running, pane.proc
            assert not live.has_class("running"), "the layout was left in the running state"

            # And removed inside it: a removed widget answers True to
            # is_mounted for as long as it exists, so that was never the check.
            pane.start(["sh", "-c", "sleep 32"])
            await live.remove()
            await pilot.pause(0.4)
            assert pane.proc is None and not pane.running, pane.proc

            # Same for a stream: l asks the question, the cable comes out while
            # it is up, and the answer would start a logcat nobody can stop.
            live.start_stream("logcat", "sh", "-c", "sleep 33")
            await pilot.pause(0.4)
            assert not live.streams, live.streams

            # A codeshare fetch outliving its screen, both ways: the page that
            # arrives after the dismissal, and the failure that arrives after it.
            (TMP / "netslow").touch()
            try:
                for down in (False, True):
                    if down:
                        (TMP / "netdown").touch()
                    app.push_screen(moabile.CodeshareScreen())
                    assert await on_screen(pilot, app, moabile.CodeshareScreen), app.screen
                    app.pop_screen()
                    for _ in range(60):          # past the fake's own sleep
                        await pilot.pause(0.05)
            finally:
                (TMP / "netslow").unlink()
                (TMP / "netdown").unlink(missing_ok=True)
    finally:
        (TMP / "frida-up").unlink(missing_ok=True)
    print("PASS a panel or a screen that goes away mid-await takes nothing with it")


_T = TypeVar("_T")


async def _async_val(v: _T) -> _T:
    return v


class _MiniApp:
    """Minimal stand-in App for fast headless unit/regression checks."""

    def __init__(self) -> None:
        self.panels: list[object] = []
        self.frida_version_history: list[str] = []
        self.frida_history: list[str] = []
        self.objection_history: list[str] = []
        self.filter_history: list[str] = []
        self.is_running = False
        self._exit = False
        self.copied: list[str] = []
        self.notes: list[str] = []

    def notify(self, msg: str, **_kw: object) -> None:
        self.notes.append(msg)

    def copy_to_clipboard(self, text: str) -> None:
        self.copied.append(text)

    async def push_screen_wait(self, *_a: object, **_kw: object) -> object:
        return None

    def push_screen(self, *_a: object, **_kw: object) -> None:
        pass

    def refresh_bindings(self) -> None:
        pass

    def call_after_refresh(self, *_a: object, **_kw: object) -> None:
        pass

    def update_styles(self, *_a: object, **_kw: object) -> None:
        pass


class StubPanel(moabile.DevicePanel):
    async def copy_in(self, local: str, remote: str) -> tuple[int, str]: return 0, "ok"
    @property
    def can_stage(self) -> bool: return True
    async def pull(self, remote: str, local: str) -> tuple[int, str]: return 0, "ok"
    async def describe(self) -> None: pass
    async def load_packages(self) -> None: pass
    async def stats(self) -> dict[str, str]: return {}
    async def system_info(self) -> None: pass
    async def install(self, path: str) -> tuple[int, str]: return 0, "ok"
    async def existing_exports(self, dest: str, *, pkg: str | None = None) -> list[Path]: return []
    async def save_app(self, into: str, *, pkg: str | None = None) -> None: pass
    async def clear_app_data(self, *, pkg: str | None = None) -> bool: return True
    async def shell_argv(self) -> tuple[list[str], str]: return ["sh"], ""
    def mirror_argv(self, port: int) -> list[str]: return ["mirror"]
    async def log_command(self, pid: str) -> list[str]: return ["log"]
    async def app_pid(self) -> str | None: return None
    async def launch_app(self) -> bool: return True
    def server_arch(self) -> str | None: return "arm64"
    async def server_files(self, ver: str, arch: str) -> list[tuple[Path, str]] | None: return []


async def test_edge_cases() -> None:
    """Exercise abstract base classes, error handlers, and boundary paths."""
    # 1. Non-existent command & echo_off
    rc, out = await moabile.sh("/nonexistent_tool_12345", timeout=1)
    assert rc == 127
    assert moabile.echo_off(-1) is False

    # 2. LogoScreen events
    logo = moabile.LogoScreen()
    logo.on_key(events.Key("enter", "enter"))
    logo.on_mouse_down(events.MouseDown(None, 0, 0, 0, 0, 1, False, False, False))

    # 3. FileList abstract methods
    fl = moabile.FileList("/tmp")
    for m, a in [
        (fl.listing, ()), (fl.delete, ("/tmp/f",)),
        (fl.rename, ("/tmp/a", "/tmp/b")), (fl.exists, ("f",)),
    ]:
        try:
            fn: Any = m
            await fn(*a)
        except NotImplementedError:
            pass

    # 4. HostList errors
    hl = moabile.HostList("/nonexistent_dir_9999")
    assert (await hl.listing())[0] != 0
    assert (await hl.delete("/nonexistent_dir_9999/f"))[0] != 0
    assert (await hl.rename("", ""))[0] != 0

    # 5. DevicePanel abstract & properties
    dp_raw = moabile.DevicePanel("dummy", cast(moabile.MOABile, _MiniApp()))
    for m, a in [
        (dp_raw.copy_in, ("", "")),
        (dp_raw.pull, ("", "")),
        (dp_raw.describe, ()),
        (dp_raw.load_packages, ()),
        (dp_raw.stats, ()),
        (dp_raw.system_info, ()),
        (dp_raw.install, ("",)),
        (dp_raw.existing_exports, ("",)),
        (dp_raw.save_app, ("",)),
        (dp_raw.clear_app_data, ()),
        (dp_raw.shell_argv, ()),
        (dp_raw.log_command, ("",)),
        (dp_raw.app_pid, ()),
        (dp_raw.launch_app, ()),
        (dp_raw.server_files, ("", "")),
    ]:
        try:
            fn = m
            await fn(*a)
        except NotImplementedError:
            pass

    try: _ = dp_raw.can_stage
    except NotImplementedError: pass
    try: _ = dp_raw.server_arch()
    except NotImplementedError: pass
    try: _ = dp_raw.mirror_argv(0)
    except NotImplementedError: pass

    dp: Any = StubPanel("dummy", cast(moabile.MOABile, _MiniApp()))
    await dp.package_chosen()
    await dp.wake_app()
    assert await dp.data_dir() == ""
    assert await dp.frida_blocker() is None
    assert dp.summary() == ""
    assert dp.cpu == "?"
    assert moabile.VERSION == "1.4.0"

    # TerminalPane pause on exit
    tp = moabile.TerminalPane(dp)
    assert tp.exited is None
    assert tp.max_history_offset == 0
    assert tp.get_visible_rows() == []
    assert tp.get_selected_text() == ""
    tp.scroll_up()
    tp.scroll_down()
    tp.exited = 1
    tp.on_key(events.Key("shift+pageup", None))
    assert tp.exited == 1
    tp.on_key(events.Key("enter", "enter"))
    assert tp.exited is None

    # Toggle frida when frida is up and kill fails with output
    dp.frida_pid = lambda: _async_val("9999")
    dp.run = lambda c, **kw: _async_val((1, "kill failed"))
    await dp.toggle_frida()
    dp.frida_pid = lambda: _async_val(None)

    # 6. DevicePanel push_as_root errors
    dp.copy_in = lambda l, r: _async_val((1, "err"))
    assert (await dp.push_as_root("l", "r")) == (1, "err")
    dp.copy_in = lambda l, r: _async_val((0, "ok"))
    dp.run = lambda c, **kw: _async_val((1, "mv failed"))
    assert (await dp.push_as_root("l", "r"))[0] == 1

    # 7. DevicePanel ensure_frida error branches
    dp.frida_pid = lambda: _async_val(None)
    dp.frida_blocker = lambda: _async_val("frida-server needs root")
    assert await dp.ensure_frida() is False
    dp.frida_blocker = lambda: _async_val(None)
    sh_orig = moabile.sh
    moabile.sh = lambda *a, **kw: _async_val((0, "no version")) if a[0] == "frida" else sh_orig(*a, **kw)
    try:
        assert await dp.ensure_frida() is False
    finally:
        moabile.sh = sh_orig

    dp.server_arch = lambda: None
    assert await dp.ensure_frida() is False

    dp.server_arch = lambda: "arm64"
    dp.server_files = lambda v, a: _async_val(None)
    dp.server_bytes = lambda: _async_val(None)
    assert await dp.ensure_frida() is False

    tfile = Path(TMP) / "dummy_local_test"
    tfile.write_text("x")
    dp.mob.push_screen_wait = lambda s: _async_val(True)
    dp.server_files = lambda v, a: _async_val([(tfile, "/remote")])
    dp.push = lambda l, r: _async_val((1, "push failed"))
    assert await dp.ensure_frida() is False

    dp.push = lambda l, r: _async_val((0, "ok"))
    dp.run = lambda c, **kw: _async_val((0, "ok"))
    dp.launch_server = lambda w: _async_val(False)
    assert await dp.ensure_frida() is False
    tfile.unlink(missing_ok=True)

    # ensure_frida custom version choice when no server on device
    dp.mob.push_screen_wait = lambda s: (
        _async_val("c") if isinstance(s, moabile.ConfirmScreen)
        else _async_val("15.2.2")
    )
    dp.server_files = lambda v, a: _async_val(None)
    assert await dp.ensure_frida() is False

    # launch_server testing: success, error log, and fallback
    dp.launch_server = moabile.DevicePanel.launch_server.__get__(dp, moabile.DevicePanel)
    dp.server_path = "/server"
    dp.frida_pid = lambda: _async_val("5432")
    assert await dp.launch_server("frida-server") is True

    dp.frida_pid = lambda: _async_val(None)
    dp.run = lambda c, **kw: (
        _async_val((0, "Unable to bind to address: Address already in use"))
        if "cat " in c else _async_val((0, "ok"))
    )
    assert await dp.launch_server("frida-server") is False

    dp.run = lambda c, **kw: _async_val((0, ""))
    assert await dp.launch_server("frida-server") is False

    # 8. warn_drift
    dp.warn_drift = moabile.DevicePanel.warn_drift.__get__(dp, moabile.DevicePanel)
    dp.frida_platform = "android"
    dp.server_path = "/server"
    dp.frida_pid = lambda: _async_val("123")
    dp.run = lambda c: _async_val((0, "frida-server-12.0.0"))
    moabile.sh = lambda *a, **kw: _async_val((0, "16.5.9")) if a[0] == "frida" else sh_orig(*a, **kw)
    try:
        await dp.warn_drift()
        fake_bin = moabile.client_frida_bin("12.0.0")
        fake_bin.parent.mkdir(parents=True, exist_ok=True)
        fake_bin.touch()
        await dp.warn_drift()
        shutil.rmtree(fake_bin.parent.parent, ignore_errors=True)
    finally:
        moabile.sh = sh_orig

    # 9. prune_cache with stale dir and clients dir preservation
    stale_dir = moabile.CACHE / "frida-stale-test"
    stale_dir.mkdir(parents=True, exist_ok=True)
    clients_dir = moabile.CLIENTS_CACHE
    clients_dir.mkdir(parents=True, exist_ok=True)
    await dp.prune_cache("16.5.9")
    assert not stale_dir.exists()
    assert clients_dir.exists()

    # 10. start_stream with OSError
    dp.start_stream("fail_stream", "/nonexistent_cmd_xyz_123")

    # 11. AndroidPanel cat_out and save_app errors
    ap: Any = moabile.AndroidPanel("emulator-5554", cast(moabile.MOABile, _MiniApp()))
    ap.root = True
    ap.props = {"ro.product.device": "pixel"}
    await ap.cat_out("/sdcard/test.txt", str(TMP))
    orig_sh = moabile.sh
    moabile.sh = lambda *a, **kw: _async_val((124, "timed out"))
    try:
        await ap.cat_out("/sdcard/test.txt", str(TMP))
    finally:
        moabile.sh = orig_sh
    ap.package = "com.test.app"
    ap.adb = lambda *a, **kw: _async_val((1, ""))
    await ap.save_app(str(TMP))
    ap.adb = lambda *a, **kw: _async_val((0, "package:/data/app/test.apk"))
    ap.pull = lambda l, r: _async_val((1, "err"))
    await ap.save_app(str(TMP))
    target_apk = Path(TMP) / "com.test.app-test.apk"
    target_apk.touch()
    try:
        assert len(await ap.existing_exports(str(TMP))) == 1
    finally:
        target_apk.unlink(missing_ok=True)

    # unpack_deb with dir entry
    dir_info = tarfile.TarInfo("dir/")
    dir_info.type = tarfile.DIRTYPE
    inner_tar = io.BytesIO()
    with tarfile.open(fileobj=inner_tar, mode="w") as tar:
        tar.addfile(dir_info)
    trap_deb = Path(TMP) / "dummy_dir.deb"
    trap_deb.write_bytes(b"!<arch>\n" + ar_member("data.tar", inner_tar.getvalue()))
    assert moabile.unpack_deb(trap_deb, Path(TMP) / "out_dir") == []
    trap_deb.unlink(missing_ok=True)
    shutil.rmtree(Path(TMP) / "out_dir", ignore_errors=True)

    # 12. IosPanel error branches
    ios: Any = moabile.IosPanel("00008030001122334455667788AABBCC", cast(moabile.MOABile, _MiniApp()))
    ios.props = {}
    assert await ios.wifi_address() is None
    ios.props = {"WiFiAddress": "aa:bb:cc:dd:ee:ff"}
    orig_sh = moabile.sh
    moabile.sh = lambda *a, **kw: _async_val((
        0, ("192.168.1.1 dev eth0 lladdr 11:22:33:44:55:66 REACHABLE\n"
            "192.168.1.105 dev eth0 lladdr aa:bb:cc:dd:ee:ff REACHABLE\n"),
    ))
    assert await ios.wifi_address() == "192.168.1.105"
    moabile.sh = orig_sh
    ios.root = False
    assert "frida-server needs root" in (await ios.frida_blocker() or "")

    moabile.sh = lambda *a, **kw: _async_val((0, "Complete\niTunesMetadata.plist missing")) if "ideviceinstaller" in a else sh_orig(*a, **kw)
    try:
        rc, out = await ios.install("/path/to/app.ipa")
        assert "iTunesMetadata" in out
    finally:
        moabile.sh = sh_orig

    ios.package = "com.target.ios"
    ios.bundle_dir = lambda **_kw: _async_val("/var/containers/Bundle/Application/uuid/Target.app")
    ios.pull = lambda l, r: _async_val((0, "ok"))
    target_ipa = Path(TMP) / "com.target.ios.ipa"
    target_ipa.touch()
    try:
        assert len(await ios.existing_exports(str(TMP))) == 1

        def fail_archive(*a: object, **kw: object) -> None:
            raise OSError("No space")

        with patch.object(moabile, "_zip_dir_preserving_symlinks", side_effect=fail_archive):
            await ios.save_app(str(TMP))
    finally:
        target_ipa.unlink(missing_ok=True)

    ios.mob.push_screen_wait = lambda scr: _async_val("invalid/login")
    await ios.set_login()

    ios.package = None
    assert await ios.dir_holding("/var/plists") == ""

    calls: list[str] = []
    ios.package = "app.com.1"
    p_app = "/var/containers/Bundle/Application/AA/App.app/Info.plist"
    def fake_single_dir(cmd: str, **kw: object) -> object:
        calls.append(cmd)
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({p_app: {"CFBundleIdentifier": "app.com.1"}})))
        return _async_val((0, f"{p_app}\n"))
    ios.run = fake_single_dir  # type: ignore[assignment]
    res = await ios.dir_holding("/var/plists")
    assert res == "/var/containers/Bundle/Application/AA/App.app", res
    assert len(calls) == 2
    assert "app.com.1" in calls[0], calls[0]
    assert "-alsF" in calls[0]

    # Binary match line extraction
    p_xyz = "/var/mobile/Containers/Data/Application/XYZ/.com.apple.mobile_container_manager.metadata.plist"
    def fake_xyz(cmd: str, **kw: object) -> object:
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({p_xyz: {"MCMMetadataIdentifier": "app.com.1"}})))
        return _async_val((0, f"Binary file {p_xyz} matches\n"))
    ios.run = fake_xyz  # type: ignore[assignment]
    assert await ios.dir_holding("/var/plists") == "/var/mobile/Containers/Data/Application/XYZ"

    # Disambiguation with plistlib (base64 dump) when multiple files match
    p_111 = "/var/mobile/Containers/Data/Application/111/.metadata.plist"
    p_222 = "/var/mobile/Containers/Data/Application/222/.metadata.plist"
    multi_out = f"{p_111}\n{p_222}\n"
    def fake_multi(cmd: str, **kw: object) -> object:
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({
                p_111: {"MCMMetadataIdentifier": "app.com.1.other"},
                p_222: {"MCMMetadataIdentifier": "app.com.1"},
            })))
        return _async_val((0, multi_out))
    ios.run = fake_multi  # type: ignore[assignment]
    assert await ios.dir_holding("/var/plists") == "/var/mobile/Containers/Data/Application/222"
    ios.package = "app.com.nomatch"
    assert await ios.dir_holding("/var/plists") == ""
    ios.package = "app.com.1"

    # Unexpanded wildcard in grep output is ignored
    ios.run = lambda *a, **kw: _async_val((0, "grep: /var/mobile/*/.plist: No such file or directory\n"))  # type: ignore[assignment]
    assert await ios.dir_holding("/var/plists") == ""

    # Real plist grep test (both binary and XML formats) with -F
    f_short = Path(TMP) / "short.plist"
    f_long = Path(TMP) / "long.plist"
    for fmt in (plistlib.FMT_BINARY, plistlib.FMT_XML):
        f_short.write_bytes(plistlib.dumps({"MCMMetadataIdentifier": "app.com.1", "MCMMetadataUUID": "111"}, fmt=fmt))
        f_long.write_bytes(plistlib.dumps({"MCMMetadataIdentifier": "app.com.1.test", "MCMMetadataUUID": "222"}, fmt=fmt))
        rc, out = await moabile.sh("sh", "-c", f"grep -alsF 'app.com.1.test' {f_short} {f_long} 2>/dev/null")
        assert rc == 0 and out.strip().splitlines() == [str(f_long)], (fmt, out)
    f_short.unlink(missing_ok=True)
    f_long.unlink(missing_ok=True)

    # data_dir tests
    ios.package = None
    assert await ios.data_dir() == ""
    ios.package = "com.test.data"
    ios.data_containers["com.test.data"] = "/cached/path"
    assert await ios.data_dir() == "/cached/path"
    ios.data_containers.clear()

    orig_dir_holding = ios.dir_holding
    try:
        # Pattern matches
        ios.dir_holding = lambda pat, **_kw: _async_val("/data/first" if "/var/mobile" in pat else "")  # type: ignore[assignment]
        assert await ios.data_dir() == "/data/first"
        assert ios.data_containers.get("com.test.data") == "/data/first"
        ios.data_containers.clear()

        # Fallback find matches (with /private/var duplicate)
        ios.package = "com.test.dataApp"
        ios.dir_holding = lambda pat, **_kw: _async_val("")  # type: ignore[assignment]
        p_find = "/var/mobile/Containers/Data/Application/FIND_UUID/.com.apple.mobile_container_manager.metadata.plist"
        p_find_priv = f"/private{p_find}"
        def fake_find_data(cmd: str, **kw: object) -> object:
            if "@plist" in cmd:
                return _async_val((0, _fake_plist_out({p_find: {"MCMMetadataIdentifier": "com.test.dataApp"}})))
            return _async_val((0, f"{p_find}\n{p_find_priv}\n"))
        ios.run = fake_find_data  # type: ignore[assignment]
        assert await ios.data_dir() == "/var/mobile/Containers/Data/Application/FIND_UUID"
        assert ios.data_containers.get("com.test.dataApp") == "/var/mobile/Containers/Data/Application/FIND_UUID"
        ios.data_containers.clear()

        # Both fail
        ios.package = "com.test.data"
        ios.run = lambda cmd, **kw: _async_val((1, ""))  # type: ignore[assignment]
        assert await ios.data_dir() == ""
    finally:
        ios.dir_holding = orig_dir_holding

    ios.run = lambda *a, **kw: _async_val((1, "some grep error"))
    await ios.dir_holding("/var/plists")

    ios.prune_cache = lambda *_a: _async_val(None)
    ios.download = lambda *a, **kw: _async_val(True)
    orig_unpack = moabile.unpack_deb
    moabile.unpack_deb = lambda *a, **kw: []
    deb_p = moabile.CACHE / "dummy_frida.deb"
    deb_p.parent.mkdir(parents=True, exist_ok=True)
    deb_p.write_bytes(b"dummy")
    try:
        assert await ios.server_files("16.5.9", "arm64") is None
    finally:
        moabile.unpack_deb = orig_unpack
        deb_p.unlink(missing_ok=True)

    # FileList abstract methods
    try: fl.title()
    except NotImplementedError: pass

    try: str(dp_raw)
    except NotImplementedError: pass
    await dp.refresh_stats()

    # TerminalPane ctrl character & stop
    term_pane: Any = moabile.TerminalPane(dp)
    term_pane.proc = type("Proc", (), {"pid": None, "poll": lambda s: None, "wait": lambda s, timeout=2: None})()
    r_fd, w_fd = os.pipe()
    os.close(w_fd)
    term_pane.fd = r_fd
    term_pane.on_key(events.Key("ctrl+c", "c"))
    term_pane.stop()

    # IosPanel remaining branches
    orig_free = moabile.port_free
    moabile.port_free = lambda port: False
    try:
        assert ios.pick_port() == 0
    finally:
        moabile.port_free = orig_free

    ios.master_said = False
    assert (await ios.open_master("")) != ""

    ios.ssh_user = "root"
    # Restored first: ios.run is still the line-1185 stub here, which swallows
    # any keyword and would hide a wrong one (`root`, not `as_root`) for good.
    # master_up mocked before calling it for real: this ios is a standalone
    # object nothing ever tears down, and the real one opens a genuine usb
    # tunnel on a real local port that would then sit there for the rest of
    # the run, taking IOS_SSH_PORT away from the ios panel phase_ios opens.
    ios.run = moabile.IosPanel.run.__get__(ios, moabile.IosPanel)
    ios.master_up = lambda: _async_val(False)
    await ios.run("id", root=True)
    ios.pull = moabile.IosPanel.pull.__get__(ios, moabile.IosPanel)
    assert (await ios.copy_in("l", "r"))[0] != 0
    assert (await ios.pull("r", "l"))[0] != 0

    ios.bundle_dir = lambda **_kw: _async_val(None)
    await ios.package_chosen()

    ios.bundle_dir = lambda **_kw: _async_val("bundle")
    ios.pull = lambda l, r: _async_val((1, "pull error"))
    await ios.save_app(str(TMP))

    ios.mob.push_screen_wait = lambda scr: _async_val(None)
    await ios.set_login()

    ios.download = lambda *a, **kw: _async_val(False)
    assert await ios.server_files("16.5.9", "arm64") is None

    deb_p = moabile.CACHE / "dummy_frida.deb"
    deb_p.parent.mkdir(parents=True, exist_ok=True)
    deb_p.write_bytes(b"dummy")
    ios.download = lambda *a, **kw: _async_val(True)
    def fail_unpack(*a: object, **kw: object) -> list[str]: raise tarfile.TarError("bad archive")
    moabile.unpack_deb = fail_unpack
    try:
        assert await ios.server_files("16.5.9", "arm64") is None
    finally:
        moabile.unpack_deb = orig_unpack
        deb_p.unlink(missing_ok=True)

    # Test copy_to_clipboard on MOABile
    app_cli = moabile.MOABile()
    from textual._context import active_app
    active_token = active_app.set(app_cli)
    app_cli.copy_to_clipboard("test_text")
    assert app_cli._clipboard == "test_text"

    # Test server_files with a deb having frida-1.0 layout
    inner_tar = io.BytesIO()
    with tarfile.open(fileobj=inner_tar, mode="w") as tar:
        for fname in ("./var/jb/usr/sbin/frida-server", "./var/jb/usr/lib/frida-1.0/frida-agent.dylib"):
            info = tarfile.TarInfo(fname)
            info.size = 10
            tar.addfile(info, io.BytesIO(b"0123456789"))
    deb_17 = moabile.CACHE / "frida_17.17.0_iphoneos-arm64.deb"
    deb_17.write_bytes(
        b"!<arch>\n" + ar_member("data.tar", inner_tar.getvalue()) + b"\0" * moabile.MIN_SERVER_BYTES
    )
    unpacked_17 = moabile.CACHE / "frida-17.17.0-iphoneos-arm64"
    shutil.rmtree(unpacked_17, ignore_errors=True)
    files_17 = await ios.server_files("17.17.0", "arm64")
    assert files_17 is not None
    remotes = [r for _l, r in files_17]
    assert any("frida-1.0/frida-agent.dylib" in r for r in remotes), remotes
    deb_17.unlink(missing_ok=True)
    shutil.rmtree(unpacked_17, ignore_errors=True)

    # Architecture fallback for iOS (arm64 -> arm)
    calls_ios_dl: list[str] = []

    async def mock_ios_dl(url: str, into: Path, quiet: bool = False, **kw: Any) -> bool:
        calls_ios_dl.append(url)
        if "iphoneos-arm.deb" in url:
            into.write_bytes(b"!<arch>\n" + ar_member("data.tar", inner_tar.getvalue()))
            return True
        return False

    ios.download = mock_ios_dl
    unpacked_fb = moabile.CACHE / "frida-15.2.2-iphoneos-arm"
    shutil.rmtree(unpacked_fb, ignore_errors=True)
    res_fallback = await ios.server_files("15.2.2", "arm64")
    assert res_fallback is not None
    assert any("iphoneos-arm64.deb" in u for u in calls_ios_dl)
    assert any("iphoneos-arm.deb" in u for u in calls_ios_dl)
    shutil.rmtree(unpacked_fb, ignore_errors=True)
    (moabile.CACHE / "frida_15.2.2_iphoneos-arm.deb").unlink(missing_ok=True)

    # Architecture fallback for Android (arm64 -> arm, x86_64 -> x86)
    android_panel = moabile.AndroidPanel("serial_and", dp.mob)
    calls_and_dl: list[str] = []

    async def mock_and_dl(url: str, into: Path, quiet: bool = False, **kw: Any) -> bool:
        calls_and_dl.append(url)
        if "android-arm.xz" in url or "android-x86.xz" in url:
            into.write_bytes(b"x" * 2_000_000)
            return True
        return False

    android_panel.download = mock_and_dl
    res_and_arm = await android_panel.server_files("15.2.2", "arm64")
    assert res_and_arm is not None
    assert any("android-arm64.xz" in u for u in calls_and_dl)
    assert any("android-arm.xz" in u for u in calls_and_dl)
    (moabile.CACHE / "frida-server-15.2.2-android-arm").unlink(missing_ok=True)

    res_and_x86 = await android_panel.server_files("15.2.2", "x86_64")
    assert res_and_x86 is not None
    assert any("android-x86_64.xz" in u for u in calls_and_dl)
    assert any("android-x86.xz" in u for u in calls_and_dl)
    (moabile.CACHE / "frida-server-15.2.2-android-x86").unlink(missing_ok=True)

    android_panel.download = lambda *a, **kw: _async_val(False)
    assert await android_panel.server_files("15.2.2", "arm64") is None

    # Client venvs and purge
    moabile.CLIENTS_CACHE.mkdir(parents=True, exist_ok=True)
    fake_v = moabile.client_venv_dir("99.99.99")
    fake_v.mkdir(parents=True, exist_ok=True)
    assert moabile.client_frida_bin("99.99.99") == fake_v / "bin" / "frida"
    assert moabile.client_objection_bin("99.99.99") == fake_v / "bin" / "objection"

    fake_v1 = moabile.client_venv_dir("1.1.1")
    fake_v2 = moabile.client_venv_dir("2.2.2")
    fake_v1.mkdir(parents=True, exist_ok=True)
    fake_v2.mkdir(parents=True, exist_ok=True)
    assert await moabile.purge_all_client_venvs() >= 3

    # ensure_client_venv branches
    v_exist = moabile.client_venv_dir("10.0.0")
    b_exist = moabile.client_frida_bin("10.0.0")
    b_exist.parent.mkdir(parents=True, exist_ok=True)
    b_exist.touch()
    (v_exist / ".ready").write_text("10.0.0\n")
    logs: list[str] = []
    assert await moabile.ensure_client_venv("10.0.0", logs.append) == b_exist
    assert not logs
    shutil.rmtree(v_exist, ignore_errors=True)

    with patch.object(Path, "mkdir", side_effect=OSError("denied")):
        assert await moabile.ensure_client_venv("10.0.1", logs.append) is None
        assert any("cannot create cache dir" in m for m in logs)
    logs.clear()

    with patch("shutil.which", return_value="/usr/bin/uv"), \
         patch("moabile.sh", return_value=(1, "uv failed")):
        assert await moabile.ensure_client_venv("10.0.2", logs.append) is None
        assert any("uv venv failed" in m for m in logs)
    logs.clear()

    async def fake_uv_fail_bin(*cmd: str, **kw: object) -> tuple[int, str]:
        return 0, "ok"

    with patch("shutil.which", return_value="/usr/bin/uv"), \
         patch("moabile.sh", side_effect=fake_uv_fail_bin):
        assert await moabile.ensure_client_venv("10.0.3", logs.append) is None
        assert any("failed to install frida 10.0.3 client" in m for m in logs)
    logs.clear()

    v_target4 = moabile.client_venv_dir("10.0.4")
    f_target4 = moabile.client_frida_bin("10.0.4")

    async def fake_uv_success(*cmd: str, **kw: object) -> tuple[int, str]:
        if "pip" in cmd:
            f_target4.parent.mkdir(parents=True, exist_ok=True)
            f_target4.touch()
        return 0, "ok"

    with patch("shutil.which", return_value="/usr/bin/uv"), \
         patch("moabile.sh", side_effect=fake_uv_success):
        assert await moabile.ensure_client_venv("10.0.4", logs.append) == f_target4
        assert any("frida 10.0.4 client ready" in m for m in logs)
    shutil.rmtree(v_target4, ignore_errors=True)
    logs.clear()

    # ensure_client_venv with uv minor series fallback
    v_target_17 = moabile.client_venv_dir("17.0.0")
    f_target_17 = moabile.client_frida_bin("17.0.0")
    uv_attempts: list[list[str]] = []

    async def fake_uv_fallback(*cmd: str, **kw: object) -> tuple[int, str]:
        uv_attempts.append(list(cmd))
        if "pip" in cmd and "frida==17.0.0" in cmd:
            return 1, "conflict with frida-tools"
        if "pip" in cmd:
            f_target_17.parent.mkdir(parents=True, exist_ok=True)
            f_target_17.touch()
        return 0, "ok"

    with patch("shutil.which", return_value="/usr/bin/uv"), \
         patch("moabile.sh", side_effect=fake_uv_fallback):
        assert await moabile.ensure_client_venv("17.0.0", logs.append) == f_target_17
        assert any("frida>=17.0.0,<17.1.0" in str(att) for att in uv_attempts)
    shutil.rmtree(v_target_17, ignore_errors=True)
    logs.clear()

    # ensure_client_venv with major range fallback and non-numeric version
    v_target_maj = moabile.client_venv_dir("18.0.0")
    f_target_maj = moabile.client_frida_bin("18.0.0")

    async def fake_uv_major_fallback(*cmd: str, **kw: object) -> tuple[int, str]:
        if "pip" in cmd and ("frida==18.0.0" in cmd or "frida>=18.0.0,<18.1.0" in cmd):
            return 1, "minor failed"
        if "pip" in cmd:
            f_target_maj.parent.mkdir(parents=True, exist_ok=True)
            f_target_maj.touch()
        return 0, "ok"

    with patch("shutil.which", return_value="/usr/bin/uv"), \
         patch("moabile.sh", side_effect=fake_uv_major_fallback):
        assert await moabile.ensure_client_venv("18.0.0", logs.append) == f_target_maj
    shutil.rmtree(v_target_maj, ignore_errors=True)

    # non-numeric version skips minor/major candidate building
    v_target_non = moabile.client_venv_dir("nonnumeric")
    f_target_non = moabile.client_frida_bin("nonnumeric")

    async def fake_uv_nonnumeric(*cmd: str, **kw: object) -> tuple[int, str]:
        if "pip" in cmd:
            f_target_non.parent.mkdir(parents=True, exist_ok=True)
            f_target_non.touch()
        return 0, "ok"

    with patch("shutil.which", return_value="/usr/bin/uv"), \
         patch("moabile.sh", side_effect=fake_uv_nonnumeric):
        assert await moabile.ensure_client_venv("nonnumeric", logs.append) == f_target_non
    shutil.rmtree(v_target_non, ignore_errors=True)
    logs.clear()

    with patch("shutil.which", return_value=None), \
         patch("moabile.sh", return_value=(1, "venv failed")):
        assert await moabile.ensure_client_venv("10.0.5", logs.append) is None
        assert any("venv creation failed" in m for m in logs)
    logs.clear()

    v_target6 = moabile.client_venv_dir("10.0.6")
    f_target6 = moabile.client_frida_bin("10.0.6")

    async def fake_venv_success(*cmd: str, **kw: object) -> tuple[int, str]:
        if "pip" in cmd[0]:
            f_target6.parent.mkdir(parents=True, exist_ok=True)
            f_target6.touch()
        return 0, "ok"

    with patch("shutil.which", return_value=None), \
         patch("moabile.sh", side_effect=fake_venv_success):
        assert await moabile.ensure_client_venv("10.0.6", logs.append) == f_target6
    shutil.rmtree(v_target6, ignore_errors=True)

    # venv fallback when objection conflicts
    v_target_fb = moabile.client_venv_dir("10.0.7")
    f_target_fb = moabile.client_frida_bin("10.0.7")

    async def fake_venv_fallback(*cmd: str, **kw: object) -> tuple[int, str]:
        if "pip" in cmd[0] and "objection" in cmd and len(cmd) > 4:
            return 1, "conflict"
        if "pip" in cmd[0]:
            f_target_fb.parent.mkdir(parents=True, exist_ok=True)
            f_target_fb.touch()
        return 0, "ok"

    with patch("shutil.which", return_value=None), \
         patch("moabile.sh", side_effect=fake_venv_fallback):
        assert await moabile.ensure_client_venv("10.0.7", logs.append) == f_target_fb
    shutil.rmtree(v_target_fb, ignore_errors=True)

    # get_frida_cmd and get_objection_cmd on DevicePanel
    dp.frida_version = ""
    assert await dp.get_frida_cmd() == "frida"
    assert await dp.get_objection_cmd() == "objection"

    dp.frida_version = "16.5.9"
    with patch("moabile.sh", return_value=(0, "16.5.9")):
        assert await dp.get_frida_cmd() == "frida"

    dp.frida_version = "15.2.0"
    v_15 = moabile.client_venv_dir("15.2.0")
    b_15 = moabile.client_frida_bin("15.2.0")
    b_15.parent.mkdir(parents=True, exist_ok=True)
    b_15.touch()
    (v_15 / ".ready").write_text("15.2.0\n")
    obj_15 = moabile.client_objection_bin("15.2.0")
    obj_15.touch()
    try:
        with patch("moabile.sh", return_value=(0, "16.5.9")):
            assert await dp.get_frida_cmd() == str(b_15)
            assert await dp.get_objection_cmd() == str(obj_15)
        b_15.unlink()
        with patch("moabile.sh", return_value=(0, "16.5.9")), \
             patch("moabile.ensure_client_venv", return_value=None):
            assert await dp.get_frida_cmd() == "frida"
            assert await dp.get_objection_cmd() == str(obj_15)
        with patch("moabile.sh", return_value=(0, "15.2.0")), \
             patch("shutil.which", return_value="/bin/objection"), \
             patch("moabile.client_objection_bin", return_value=Path("/nonexistent")):
            assert await dp.get_objection_cmd() == "objection"
    finally:
        shutil.rmtree(v_15, ignore_errors=True)
    dp.frida_version = "15.9.9"
    v_new = moabile.client_venv_dir("15.9.9")
    obj_new = moabile.client_objection_bin("15.9.9")
    try:
        with patch("moabile.ensure_client_venv", return_value=None):
            assert await dp.get_objection_cmd() == "objection"

        async def fake_ensure(v: str, log: object) -> Path:
            obj_new.parent.mkdir(parents=True, exist_ok=True)
            obj_new.touch()
            return obj_new

        with patch("moabile.ensure_client_venv", side_effect=fake_ensure):
            assert await dp.get_objection_cmd() == str(obj_new)
    finally:
        shutil.rmtree(v_new, ignore_errors=True)
    dp.frida_version = ""

    # purge_frida on DevicePanel
    dp.junk_files = lambda: "/tmp/junk"
    dp.do_purge = lambda **kw: _async_val(None)
    dp.mob.push_screen_wait = lambda s: _async_val("a")
    fake_v = moabile.client_venv_dir("88.88.88")
    fake_v.mkdir(parents=True, exist_ok=True)
    await dp.purge_frida()
    assert not fake_v.exists()

    fake_v = moabile.client_venv_dir("77.77.77")
    fake_v.mkdir(parents=True, exist_ok=True)
    dp.frida_version = "77.77.77"
    dp.mob.push_screen_wait = lambda s: _async_val(True)
    await dp.purge_frida()
    assert fake_v.exists()
    assert await moabile.purge_all_client_venvs() >= 1
    assert not fake_v.exists()

    dp.mob.push_screen_wait = lambda s: _async_val(False)
    await dp.purge_frida()
    dp.frida_version = ""

    # ConfirmScreen extra key callback
    cs = moabile.ConfirmScreen("q", "y", "n", extra=("a", "all"))
    cs.dismiss = lambda res: setattr(cs, "res", res)
    cs.res = None
    cs.on_key(events.Key("a", "a"))
    assert cs.res == "a"

    # check_art_module on Android
    ap._art_warned = True
    assert await ap.check_art_module() is True

    ap._art_warned = False
    ap.adb = lambda *a, **kw: _async_val((0, "package:com.android.providers.telephony"))
    assert await ap.check_art_module() is True

    ap._art_warned = False
    ap.root = True
    adb_art_cmds: list[tuple[object, ...]] = []

    async def fake_art_adb(*args: object, **kw: object) -> tuple[int, str]:
        adb_art_cmds.append(args)
        if any("com.google.android.art" in str(a) for a in args) and "uninstall" not in str(args):
            return 0, "package:/data/apex/active/com.google.android.art@341511000.apex"
        if args == ("shell", "pm", "uninstall", "com.google.android.art"):
            return 1, "Failure [DELETE_FAILED_INTERNAL_ERROR]"
        if "su" in args and "pm uninstall" in str(args):
            return 0, "Success"
        return 0, ""

    # detect_art_update branches
    ap.adb = lambda *a, **kw: _async_val((1, "error"))
    assert await ap.detect_art_update() is False
    ap.adb = lambda *a, **kw: _async_val((0, "package:/system/apex/com.google.android.art"))
    assert await ap.detect_art_update() is False
    ap.adb = lambda *a, **kw: _async_val(
        (0, "package:/data/apex/active/com.google.android.art@341511000.apex")
    )
    assert await ap.detect_art_update() is True

    ap.adb = fake_art_adb
    ap.mob.push_screen_wait = lambda s: _async_val(True)
    assert await ap.check_art_module() is False
    assert any("reboot" in str(c) for c in adb_art_cmds)

    ap._art_warned = False
    ap.root = False
    adb_art_cmds.clear()
    # Non-root uninstall failure must NOT reboot
    assert await ap.check_art_module() is False
    assert not any("reboot" in str(c) for c in adb_art_cmds)
    # Non-root uninstall success DOES reboot
    ap._art_warned = False
    ap.adb = lambda *a, **kw: (
        adb_art_cmds.append(a),
        _async_val(
            (0, "package:/data/apex/active/com.google.android.art@341511000.apex")
            if "uninstall" not in str(a) else (0, "Success")
        ),
    )[1]
    assert await ap.check_art_module() is False
    assert any("reboot" in str(c) for c in adb_art_cmds)

    ap._art_warned = False
    ap.mob.push_screen_wait = lambda s: _async_val(False)
    assert await ap.check_art_module() is True
    assert ap._art_warned is True

    # ensure_frida aborted by check_art_module
    ap.root = True
    with patch.object(ap, "frida_pid", new=AsyncMock(return_value=None)), \
         patch.object(ap, "check_art_module", return_value=False):
        assert await ap.ensure_frida() is False

    # system_info with has_art_module
    ap.has_art_module = True
    ap.root = True
    ap.adb = lambda *a, **kw: _async_val((0, "@proxy\nnone\n"))
    await ap.system_info()
    ap.has_art_module = False

    # clear_app_data on Android
    ap.package = "com.target.app"
    ap.root = True
    adb_clear_calls: list[str] = []

    async def fake_clear_adb(*args: object, **kw: object) -> tuple[int, str]:
        adb_clear_calls.append(" ".join(str(a) for a in args))
        if "su" not in args:
            return 1, "failed"
        return 0, "Success"

    ap.adb = fake_clear_adb
    assert await ap.clear_app_data() is True
    assert any("su" in c for c in adb_clear_calls)

    ap.root = False
    ap.adb = lambda *a, **kw: _async_val((1, "failed"))
    assert await ap.clear_app_data() is False
    ap.package = ""
    assert await ap.clear_app_data() is False

    # IosPanel app_group_dirs
    ios.package = ""
    assert await ios.app_group_dirs() == []
    ios.package = "com.target.app"
    g_u1 = "/var/mobile/Containers/Shared/AppGroup/UUID1/.com.apple.mobile_container_manager.metadata.plist"
    g_u2 = "/var/mobile/Containers/Shared/AppGroup/UUID2/.com.apple.mobile_container_manager.metadata.plist"
    mock_grp = (
        "Permission denied\n"
        "No such file or directory\n"
        "/var/mobile/Containers/Shared/AppGroup/*/bad.plist\n"
        f"{g_u1}\n{g_u1}\n{g_u2}\n"
    )
    def fake_grp_all(cmd: str, **kw: object) -> object:
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({
                g_u1: {"MCMMetadataIdentifier": "group.com.target.app"},
                g_u2: {"MCMMetadataIdentifier": "group.com.target.app.ext"},
            })))
        return _async_val((0, mock_grp))
    ios.run = fake_grp_all  # type: ignore[assignment]
    assert await ios.app_group_dirs() == [
        "/var/mobile/Containers/Shared/AppGroup/UUID1",
        "/var/mobile/Containers/Shared/AppGroup/UUID2",
    ]

    # Disambiguation with plistlib when multiple app group plists match (reject prefix collision)
    multi_grp = f"{g_u1}\n{g_u2}\n"
    def fake_grp_multi(cmd: str, **kw: object) -> object:
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({
                g_u1: {"MCMMetadataIdentifier": "group.com.target.app"},
                g_u2: {"MCMMetadataIdentifier": "group.com.target.apphelper"},
            })))
        return _async_val((0, multi_grp))
    ios.run = fake_grp_multi  # type: ignore[assignment]
    assert await ios.app_group_dirs() == ["/var/mobile/Containers/Shared/AppGroup/UUID1"]

    # clear_app_data on iOS
    ios.package = "com.target.app"
    ios.proc_name = "TargetApp"
    ios_calls: list[str] = []
    ios.app_pid = lambda: _async_val("9999")
    ios.run = lambda cmd, **kw: (ios_calls.append(cmd), _async_val((0, "ok")))[1]
    ios.all_data_dirs = lambda **_kw: _async_val(["/var/mobile/Containers/Data/Application/XYZ"])
    ios.app_group_dirs = lambda **_kw: _async_val([
        "/var/mobile/Containers/Shared/AppGroup/GRP1",
        "/var/mobile/Containers/Data/Application/XYZ",
    ])
    assert await ios.clear_app_data() is True
    assert any("kill -9 9999" in c for c in ios_calls)
    assert any("killall -9 TargetApp" in c for c in ios_calls)
    assert any("cfprefsd" in c for c in ios_calls)
    assert any("GRP1" in c for c in ios_calls)
    assert any("XYZ" in c for c in ios_calls)

    # clear_app_data when not running and no proc_name
    ios.proc_name = ""
    ios.app_pid = lambda: _async_val(None)
    ios.app_group_dirs = lambda **_kw: _async_val([])
    assert await ios.clear_app_data() is True

    # clear_app_data with app having bundle_dir and exact process/package scope
    ios.package = "com.example.DemoServiceApp"
    ios.proc_name = "DemoServiceApp"
    ios.bundle_dir = lambda **_kw: _async_val("/Applications/DemoService.app")
    demo_calls: list[str] = []
    ios.run = lambda cmd, **kw: (demo_calls.append(cmd), _async_val((0, "ok")))[1]
    assert await ios.clear_app_data() is True
    assert any("pkill -9 -f '/Applications/DemoService\\.app'" in c for c in demo_calls), demo_calls
    assert any("pkill -9 -x DemoServiceApp" in c for c in demo_calls), demo_calls
    assert any("defaults delete com.example.DemoServiceApp" in c for c in demo_calls), demo_calls

    # clear_app_data for system app with no data container but bundle_dir found
    ios.package = "com.example.sysapp"
    ios.proc_name = "SysApp"
    ios.all_data_dirs = lambda **_kw: _async_val([])
    ios.bundle_dir = lambda **_kw: _async_val("/Applications/SystemApp.app")
    assert await ios.clear_app_data() is True

    # clear_app_data when neither data_dir nor bundle_dir found
    ios.bundle_dir = lambda **_kw: _async_val("")
    assert await ios.clear_app_data() is False

    ios.all_data_dirs = lambda **_kw: _async_val(["/var/mobile/Containers/Data/Application/XYZ"])
    ios.run = lambda cmd, **kw: _async_val((1, "permission denied"))
    assert await ios.clear_app_data() is False
    ios.package = ""
    assert await ios.clear_app_data() is False

    # all_data_dirs on iOS: matches extensions in PluginKitPlugin but NEVER sibling apps in Data/Application
    ios.all_data_dirs = moabile.IosPanel.all_data_dirs.__get__(ios, moabile.IosPanel)
    ios.data_containers.clear()
    assert await ios.all_data_dirs() == []
    ios.package = "com.test.app"
    ios.data_containers["com.test.app"] = "/var/mobile/Containers/Data/Application/STALE"
    p_d1 = "/var/mobile/Containers/Data/Application/P1/metadata.plist"
    p_d2 = "/var/mobile/Containers/Data/PluginKitPlugin/P2/metadata.plist"
    p_d3 = "/var/mobile/Containers/Data/Application/P3/metadata.plist"
    def fake_all_data(cmd: str, **kw: object) -> object:
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({
                p_d1: {"MCMMetadataIdentifier": "com.test.app"},
                p_d2: {"MCMMetadataIdentifier": "com.test.app.ext"},
                p_d3: {"MCMMetadataIdentifier": "com.test.app.uat"},
            })))
        return _async_val((0, f"Permission denied\n{p_d1}\n{p_d2}\n{p_d3}\n*invalid.plist\n"))
    ios.run = fake_all_data  # type: ignore[assignment]
    assert await ios.all_data_dirs() == [
        "/var/mobile/Containers/Data/Application/P1",
        "/var/mobile/Containers/Data/PluginKitPlugin/P2",
    ]

    # all_data_dirs disambiguation with plistlib and /private/var deduplication
    ios.data_containers.clear()
    m1 = "/var/mobile/Containers/Data/Application/D1/.com.apple.mobile_container_manager.metadata.plist"
    m1p = f"/private{m1}"
    m2 = "/var/mobile/Containers/Data/Application/D2/.com.apple.mobile_container_manager.metadata.plist"
    def fake_data_multi(cmd: str, **kw: object) -> object:
        if "@plist" in cmd:
            return _async_val((0, _fake_plist_out({
                m1: {"MCMMetadataIdentifier": "com.test.app"},
                m2: {"MCMMetadataIdentifier": "com.test.apphelper"},
            })))
        return _async_val((0, f"{m1}\n{m1p}\n{m2}\n"))
    ios.run = fake_data_multi  # type: ignore[assignment]
    assert await ios.all_data_dirs() == ["/var/mobile/Containers/Data/Application/D1"]

    # IosPanel server_bytes fallbacks
    ios.jb = "/var/jb"
    with patch.object(moabile.DevicePanel, "server_bytes", return_value=None):
        ios.run = lambda c, **kw: _async_val((0, "123456")) if "wc -c < /usr/sbin" in c else _async_val((0, "ok"))
        assert await ios.server_bytes() == 123456
        assert ios._detected_server_path == "/usr/sbin/frida-server"

    ios.jb = ""
    with patch.object(moabile.DevicePanel, "server_bytes", return_value=None):
        ios.run = lambda c, **kw: _async_val((0, "654321")) if "wc -c < /var/jb" in c else _async_val((0, "ok"))
        assert await ios.server_bytes() == 654321
        assert ios._detected_server_path == "/var/jb/usr/sbin/frida-server"
    ios.jb = "/var/jb"

    # IosPanel server_files without agent
    inner_tar_noagent = io.BytesIO()
    with tarfile.open(fileobj=inner_tar_noagent, mode="w") as tar:
        info = tarfile.TarInfo("./var/jb/usr/sbin/frida-server")
        info.size = 5
        tar.addfile(info, io.BytesIO(b"12345"))
    deb_noagent = moabile.CACHE / "frida_noagent_iphoneos-arm64.deb"
    deb_noagent.write_bytes(b"!<arch>\n" + ar_member("data.tar", inner_tar_noagent.getvalue()))
    ios.download = lambda *a, **kw: _async_val(True)
    assert await ios.server_files("noagent", "arm64") is None
    deb_noagent.unlink(missing_ok=True)

    # IosPanel master_up password prompts
    ios.master = None
    ios.master_said = False
    ios.master_up = moabile.IosPanel.master_up.__get__(ios, moabile.IosPanel)
    ios.tunnel_up = lambda: _async_val(True)
    ios.open_master = lambda pw: _async_val("Permission denied") if not pw else _async_val("Wrong password")
    ios.mob.push_screen_wait = lambda s: _async_val("")
    assert await ios.master_up() is False
    assert ios.master_said is True

    ios.master_said = False
    ios.mob.push_screen_wait = lambda s: _async_val("wrong_pw")
    assert await ios.master_up() is False
    assert ios.master_said is True
    ios.master_said = False

    # IosPanel master_up connection error & OpenSSH guidance
    assert moabile.IosPanel.is_connection_error(
        "connect to host 127.0.0.1 port 2222: Connection refused"
    ) is True
    assert moabile.IosPanel.is_connection_error("Permission denied") is False
    ios.open_master = lambda pw: _async_val("ssh: connect to host 127.0.0.1 port 2222: Connection refused")
    assert await ios.master_up() is False
    assert any("To enable SSH on jailbroken iOS" in t for t in ios.log_history)
    ios.master_said = False

    ios.open_master = lambda pw: _async_val("Permission denied") if pw == "alpine" else _async_val(
        "Connection reset by peer"
    )
    ios.mob.push_screen_wait = lambda s: _async_val("wrong_pw")
    assert await ios.master_up() is False
    assert ios.master_said is True
    ios.master_said = False

    # IosPanel tunnel_up timeout
    ios.tunnel_up = moabile.IosPanel.tunnel_up.__get__(ios, moabile.IosPanel)
    orig_ticks = moabile.TUNNEL_TICKS
    moabile.TUNNEL_TICKS = 1
    fake_tunnel = type("Proc", (), {
        "pid": None,
        "poll": lambda s: None,
        "terminate": lambda s: None,
        "wait": lambda s, timeout=None: None,
        "kill": lambda s: None,
    })()
    ios.tunnel = None
    orig_popen = subprocess.Popen
    def fake_popen(*args: object, **kwargs: object) -> object:
        if args and isinstance(args[0], (list, tuple)) and args[0] and "iproxy" in str(args[0][0]):
            return fake_tunnel
        return orig_popen(*args, **kwargs)

    moabile._HELP[("iproxy", "--udid")] = True
    with patch("subprocess.Popen", side_effect=fake_popen), \
         patch("moabile.port_listening", return_value=False):
        assert await ios.tunnel_up() is False
    moabile.TUNNEL_TICKS = orig_ticks
    ios.tunnel = None

    # unpack_deb with symlink member (source is None)
    sym_inner = io.BytesIO()
    with tarfile.open(fileobj=sym_inner, mode="w") as tar:
        sym = tarfile.TarInfo("var/jb/symlink")
        sym.type = tarfile.SYMTYPE
        sym.linkname = "target"
        tar.addfile(sym)
    sym_deb = Path(TMP) / "sym.deb"
    sym_deb.write_bytes(b"!<arch>\n" + ar_member("data.tar", sym_inner.getvalue()))
    assert moabile.unpack_deb(sym_deb, Path(TMP) / "sym_out") == []
    sym_deb.unlink(missing_ok=True)
    shutil.rmtree(Path(TMP) / "sym_out", ignore_errors=True)

    # TerminalPane _pause_on_exit and dismiss on key press
    tp = moabile.TerminalPane(dp)
    tp.proc = type(
        "Proc", (), {"pid": None, "poll": lambda s: None, "wait": lambda s, timeout=None: None}
    )()
    tp._pause_on_exit(1)
    assert tp.exited == 1
    key_dismiss = events.Key("enter", "enter")
    with patch.object(moabile.TerminalPane, "app", app_cli), \
         patch.object(app_cli, "push_screen"):
        tp.on_key(key_dismiss)

    # MOABile copy_to_clipboard and _clipboard_via
    app_cli._clipboard_via(["cat"], "clipboard text")
    with patch("sys.platform", "darwin"), patch.object(app_cli, "run_worker") as rw:
        app_cli.copy_to_clipboard("mac text")
        assert rw.called
    with patch("sys.platform", "linux"), \
         patch.dict("os.environ", {"WAYLAND_DISPLAY": "wayland-0"}, clear=True), \
         patch("shutil.which", side_effect=lambda x: "/bin/wl-copy" if x == "wl-copy" else None), \
         patch.object(app_cli, "run_worker") as rw:
        app_cli.copy_to_clipboard("wl text")
        assert rw.called
    with patch("sys.platform", "linux"), \
         patch.dict("os.environ", {"DISPLAY": ":0"}, clear=True), \
         patch("shutil.which", side_effect=lambda x: "/bin/xclip" if x == "xclip" else None), \
         patch.object(app_cli, "run_worker") as rw:
        app_cli.copy_to_clipboard("xclip text")
        assert rw.called
    with patch("sys.platform", "linux"), \
         patch.dict("os.environ", {"DISPLAY": ":0"}, clear=True), \
         patch("shutil.which", side_effect=lambda x: "/bin/xsel" if x == "xsel" else None), \
         patch.object(app_cli, "run_worker") as rw:
        app_cli.copy_to_clipboard("xsel text")
        assert rw.called
    with patch("sys.platform", "linux"), \
         patch.dict("os.environ", {}, clear=True), \
         patch("shutil.which", return_value="/bin/xclip"), \
         patch.object(app_cli, "run_worker") as rw:
        app_cli.copy_to_clipboard("headless text")
        assert not rw.called

    # log_history truncation and _flush keyword styling
    dp.log_history.clear()
    for i in range(10005):
        dp.write(f"line {i}")
    assert len(dp.log_history) == 10000
    assert dp.log_history[0] == "line 5"

    # format_log_lines & StreamPane append_lines / live filter
    formatted = moabile.format_log_lines(["plain line", "target here and target"], "target")
    assert "target here and target" in formatted.plain and len(formatted.spans) == 2
    assert moabile.format_log_lines(["a", "b"]).plain == "a\nb"
    sp_unit = moabile.StreamPane(dp, "logcat", "logcat")
    sp_unit.append_lines([])
    sp_unit.append_lines(["alpha beta", "gamma delta"])
    assert len(sp_unit._raw) == 2
    sp_unit.clear()
    assert len(sp_unit._raw) == 0
    dp.stream_panes["logcat"] = sp_unit
    sp_unit.stop()
    sp_unit.stop()
    assert moabile.step_input_history(Input(), [], 0, None, -1) == (0, None)

    # push with can_stage = False and mkdir -p only on missing path errors
    dp.push = moabile.DevicePanel.push.__get__(dp, moabile.DevicePanel)
    copy_calls = 0
    mkdir_cmds: list[str] = []

    async def fake_push_copy(l: str, r: str) -> tuple[int, str]:
        nonlocal copy_calls
        copy_calls += 1
        return (1, "No such file or directory") if copy_calls == 1 else (0, "ok")

    async def rec_run(cmd: str, **_kw: object) -> tuple[int, str]:
        mkdir_cmds.append(cmd)
        return 0, "ok"

    dp.copy_in = fake_push_copy
    dp.run = rec_run
    with patch.object(StubPanel, "can_stage", False):
        assert (await dp.push("/tmp/local", "/remote/dir/file"))[0] == 0
        assert copy_calls == 2 and mkdir_cmds == ["mkdir -p -- /remote/dir"]
        mkdir_cmds.clear()
        assert (await dp.push("/tmp/local", "/remote/dir", as_dir=True))[0] == 0
        assert mkdir_cmds == []
        dp.copy_in = lambda _l, _r: _async_val((1, "No such file or directory"))
        assert (await dp.push("/tmp/local", "/remote/target", as_dir=True))[0] == 1
        assert mkdir_cmds == ["mkdir -p -- /remote/target"]
        mkdir_cmds.clear()
        dp.copy_in = lambda _l, _r: _async_val((1, "Permission denied"))
        assert (await dp.push("/tmp/local", "/remote/denied"))[0] == 1
        assert mkdir_cmds == []

    # AndroidPanel.cat_out timeout & OSError
    proc_mock = type("Proc", (), {
        "pid": 1234,
        "communicate": lambda s: _async_val((b"", b"")),
        "wait": lambda s: _async_val(None),
        "returncode": 0,
    })()

    async def fake_timeout_wait(fut: object, timeout: object = None) -> None:
        if asyncio.iscoroutine(fut):
            fut.close()
        raise asyncio.TimeoutError()

    with patch.object(ap, "su", new=lambda *a, **kw: _async_val((0, ""))), \
         patch("asyncio.create_subprocess_exec", return_value=proc_mock), \
         patch("asyncio.wait_for", side_effect=fake_timeout_wait), \
         patch("os.getpgid", return_value=1234), \
         patch("os.killpg"):
        rc, err = await ap.cat_out("/remote/test", str(TMP / "dest"))
        assert rc == 1 and "timed out" in err

    with patch.object(ap, "su", new=lambda *a, **kw: _async_val((0, ""))):
        rc, err = await ap.cat_out("/remote/test", "/nonexistent_dir/impossible/dest")
        assert rc == 1

    # MOABile action_clear_app_data branches
    with patch.object(dp, "clear_app_data", new=AsyncMock(return_value=True)) as m_cad:
        app_cli.target = lambda: None
        await moabile.MOABile.action_clear_app_data.__wrapped__(app_cli)
        assert not m_cad.called

        app_cli.target = lambda: dp
        dp.serial = "emulator-5554"
        dp.package = ""
        await moabile.MOABile.action_clear_app_data.__wrapped__(app_cli)
        assert not m_cad.called

        dp.package = "com.test"
        app_cli.push_screen_wait = lambda s: _async_val(False)
        await moabile.MOABile.action_clear_app_data.__wrapped__(app_cli)
        assert not m_cad.called

        app_cli.push_screen_wait = lambda s: _async_val(True)
        await moabile.MOABile.action_clear_app_data.__wrapped__(app_cli)
        m_cad.assert_awaited_once_with(pkg="com.test")
        dp.package = ""

    # MOABile action_frida_purge standalone branches
    app_cli.target = lambda: None
    with patch.object(moabile.MOABile, "active", None):
        fake_v_purge = moabile.client_venv_dir("44.44.44")
        fake_v_purge.mkdir(parents=True, exist_ok=True)
        app_cli.push_screen_wait = lambda s: _async_val(False)
        await moabile.MOABile.action_frida_purge.__wrapped__(app_cli)
        assert fake_v_purge.exists()

        app_cli.push_screen_wait = lambda s: _async_val(True)
        await moabile.MOABile.action_frida_purge.__wrapped__(app_cli)
        assert not fake_v_purge.exists()

        await moabile.MOABile.action_frida_purge.__wrapped__(app_cli)

    # MOABile action_leave_terminal
    tp_test = moabile.TerminalPane(dp)
    tp_test.action_leave_terminal = lambda: setattr(tp_test, "_left", True)
    with patch.object(moabile.MOABile, "focused", tp_test):
        app_cli.action_leave_terminal()
    assert getattr(tp_test, "_left", False) is True

    # MOABile action_frida_client & action_objection without package
    app_cli.target = lambda: dp
    dp.package = ""
    await moabile.MOABile.action_frida_client.__wrapped__(app_cli)
    await moabile.MOABile.action_objection.__wrapped__(app_cli)

    # MOABile action_install confirm cancel
    orig_push = app_cli.push_screen_wait

    async def fake_install_screens(scr: object) -> object:
        if isinstance(scr, moabile.ScriptScreen):
            return "/tmp/fake.apk"
        if isinstance(scr, moabile.ConfirmScreen):
            return False
        return None

    app_cli.push_screen_wait = fake_install_screens
    await moabile.MOABile.action_install.__wrapped__(app_cli)
    app_cli.push_screen_wait = orig_push

    # unpack_deb extractfile returning None
    deb_none_member = io.BytesIO()
    with tarfile.open(fileobj=deb_none_member, mode="w") as tar:
        ti = tarfile.TarInfo("var/jb/dummy")
        ti.size = 5
        tar.addfile(ti, io.BytesIO(b"12345"))
    deb_none = Path(TMP) / "deb_none.deb"
    deb_none.write_bytes(b"!<arch>\n" + ar_member("data.tar", deb_none_member.getvalue()))
    with patch("tarfile.TarFile.extractfile", return_value=None):
        assert moabile.unpack_deb(deb_none, Path(TMP) / "none_out") == []
    deb_none.unlink(missing_ok=True)
    shutil.rmtree(Path(TMP) / "none_out", ignore_errors=True)

    # TerminalPane._readable when not data and proc still running
    tp_read = moabile.TerminalPane(dp)
    tp_read.proc = type("Proc", (), {
        "pid": None,
        "poll": lambda s: None,
        "wait": lambda s, timeout=None: (_ for _ in ()).throw(
            subprocess.TimeoutExpired(["c"], 0.1)),
    })()
    tp_read.fd = None
    with patch("moabile._reap_force"):
        tp_read._readable()

    # spawn_on_pty child preexec_fn coverage
    def fake_popen_exec_child(*a: object, **kw: object) -> object:
        if "preexec_fn" in kw and callable(kw["preexec_fn"]):
            with patch("os.setsid"), patch.object(moabile.fcntl, "ioctl"):
                kw["preexec_fn"]()
        return type("Proc", (), {"pid": None})()

    with patch("subprocess.Popen", side_effect=fake_popen_exec_child):
        _p_pty, fd_pty = moabile.spawn_on_pty(["echo"])
        os.close(fd_pty)

    # HostList entry_selected with non-ValueItem or empty
    hl_bad = moabile.HostList("/tmp")
    evt_bad = type("Evt", (), {"item": moabile.ListItem(), "stop": lambda s: None})()
    hl_bad.entry_selected(evt_bad)

    # HostList listing with is_dir raising OSError
    bad_entry = type("Entry", (), {
        "is_dir": lambda s: (_ for _ in ()).throw(OSError("stale")),
        "name": "bad_entry",
    })()
    with patch("os.scandir") as mock_scan:
        mock_scan.return_value.__enter__.return_value = [bad_entry]
        rc, out = await hl_bad.listing()
        assert rc == 0

    # FilesScreen.focused_side with non-FileList focus
    fs_test = moabile.FilesScreen(dp)
    fs_test._app = app_cli
    fs_test.notify = lambda *a, **kw: None
    with patch.object(moabile.FilesScreen, "focused", new_callable=PropertyMock, return_value=None):
        assert fs_test.focused_side() is None

    # FilesScreen.action_reload
    fs_test.action_reload()

    # FilesScreen.action_app_dir when package is empty
    dp.package = ""
    await fs_test.action_app_dir.__wrapped__(fs_test)

    # FilesScreen.action_app_dir when data_dir is empty
    dp.package = "com.test"
    dp.data_dir = lambda: _async_val("")
    await fs_test.action_app_dir.__wrapped__(fs_test)
    dp.package = ""

    # FilesScreen.file_at_cursor when nothing is highlighted
    with patch.object(fs_test, "focused_side", return_value=fs_test.host), \
         patch.object(fs_test.host, "highlighted", return_value=""):
        assert fs_test.file_at_cursor() is None

    # FilesScreen.action_rename with empty or unchanged name
    app_cli.push_screen_wait = lambda s: _async_val("file.txt")
    with patch.object(fs_test, "file_at_cursor", return_value=(fs_test.host, "/tmp/file.txt")):
        await fs_test.action_rename.__wrapped__(fs_test)

    # FilesScreen.action_rename when target is an existing directory
    app_cli.push_screen_wait = lambda s: _async_val("somedir")
    with patch.object(fs_test, "file_at_cursor", return_value=(fs_test.host, "/tmp/file.txt")), \
         patch.object(fs_test.host, "is_dir", new=AsyncMock(return_value=True)):
        await fs_test.action_rename.__wrapped__(fs_test)

    # FilesScreen.report with rc != 0
    fs_test.report(1, "error occurred")

    # ScriptScreen and CodeshareScreen reload actions
    ss_test = moabile.ScriptScreen("/tmp")
    ss_test.side.reload = lambda: None
    ss_test.action_reload()
    cs_test = moabile.CodeshareScreen()
    cs_test.load = lambda: None
    cs_test.action_reload()
    assert cs_test.found_for is None

    # DevicePanel.refresh_stats detached during stats
    class DetachPanel(StubPanel):
        @property
        def is_attached(self) -> bool:
            return not getattr(self, "_detached", False)

    dp_detach = DetachPanel("detach_test", app_cli)

    async def fake_stats_detach() -> dict[str, str]:
        dp_detach._detached = True
        return {}

    dp_detach._detached = False
    dp_detach.stats = fake_stats_detach
    await dp_detach.refresh_stats()

    # DevicePanel.ensure_frida empty or invalid custom version or existing frida_version
    dp.frida_pid = lambda: _async_val(None)
    dp.server_bytes = lambda: _async_val(None)
    dp.mob.push_screen_wait = lambda scr: (
        _async_val("") if isinstance(scr, moabile.AskScreen) else _async_val("c")
    )
    assert await dp.ensure_frida() is False

    dp.mob.push_screen_wait = lambda scr: (
        _async_val("../bad;ver") if isinstance(scr, moabile.AskScreen) else _async_val("c")
    )
    assert await dp.ensure_frida() is False

    # push_as_root with as_dir=True, as_dir=False, and directory replacement
    dp.staging_dir = "/var/mobile"
    dp.copy_in = lambda l, r: _async_val((0, "ok"))
    root_cmds: list[str] = []

    async def rec_root_run(cmd: str, **_kw: object) -> tuple[int, str]:
        root_cmds.append(cmd)
        return 0, "ok"

    dp.run = rec_root_run
    rc_sys, out_sys = await dp.push_as_root("/tmp/Library", "/var/mobile/Dest", as_dir=True)
    assert rc_sys == 0 and "/var/mobile/Dest/Library" in out_sys
    rc_exact, out_exact = await dp.push_as_root("/tmp/Library", "/var/mobile/Dest")
    assert rc_exact == 0 and "/var/mobile/Dest " in out_exact
    push_dir = TMP / "push_dir"
    push_dir.mkdir(exist_ok=True)
    root_cmds.clear()
    rc_dir, out_dir = await dp.push_as_root(str(push_dir), "/var/mobile/Dest", as_dir=True)
    assert rc_dir == 0 and "/var/mobile/Dest/push_dir" in out_dir
    assert any(".moabile-old-" in c and "else mv -- " in c for c in root_cmds), root_cmds
    push_dir.rmdir()

    # TerminalPane.start when exited is not None
    tp_exited = moabile.TerminalPane(dp)
    tp_exited.exited = 2
    tp_exited.call_after_refresh = lambda *a, **kw: None  # type: ignore[assignment]
    tp_exited.start(["echo", "ok"])
    assert tp_exited.exited is None and tp_exited.starting is True
    tp_exited.stop()

    # DevicePanel.launch_server with long error output
    dp.frida_pid = lambda: _async_val(None)
    dp.run = lambda c, **kw: _async_val((0, "err_" * 40))

    async def fake_sleep(*a: object, **kw: object) -> None:
        pass

    with patch("asyncio.sleep", side_effect=fake_sleep):
        assert await dp.launch_server("frida-server") is False

    # DevicePanel._stream with OSError
    with patch("asyncio.create_subprocess_exec", side_effect=OSError("stream failed")):
        await dp._stream.__wrapped__(dp, "bad_name", ("bad_exec",))

    # IosPanel edge cases with fresh panel
    ios_test: Any = moabile.IosPanel("00008030001122334455667788AABBCC", cast(moabile.MOABile, _MiniApp()))

    # IosPanel.master_up tunnel failure and master_said recheck
    with patch.object(ios_test, "tunnel_up", return_value=False):
        assert await ios_test.master_up() is False
    with patch.object(ios_test, "tunnel_up", return_value=True):
        ios_test.master = None
        ios_test.master_said = True
        assert await ios_test.master_up() is False
        ios_test.master_said = False

    # IosPanel.open_master spawn_on_pty OSError and prompt denial
    with patch("moabile.spawn_on_pty", side_effect=OSError("pty failed")):
        res_err = await ios_test.open_master("alpine")
        assert "ssh: pty failed" in res_err

    # IosPanel.open_master repeated prompt / password refused (asked > 1)
    orig_master_ticks = moabile.SSH_MASTER_TICKS
    moabile.SSH_MASTER_TICKS = 5
    fake_pty_proc = type("Proc", (), {
        "pid": None,
        "poll": lambda s: None,
        "wait": lambda s, timeout=None: 0,
    })()
    ticks_count = 0

    def fake_echo_off(fd: int) -> bool:
        nonlocal ticks_count
        ticks_count += 1
        return ticks_count in (1, 3)

    p_pty, s_pty = moabile.pty.openpty()
    os.close(s_pty)
    with patch("moabile.spawn_on_pty", return_value=(fake_pty_proc, p_pty)), \
         patch("moabile.echo_off", side_effect=fake_echo_off), \
         patch("moabile._reap_force"):
        res_refused = await ios_test.open_master("alpine")
        assert res_refused in ("***", "the password was refused")
    moabile.SSH_MASTER_TICKS = orig_master_ticks

    # IosPanel.open_master denied without prompt
    fake_denied_proc = type("Proc", (), {
        "pid": None,
        "poll": lambda s: 1,
        "wait": lambda s, timeout=None: 1,
    })()
    p_pty2, s_pty2 = moabile.pty.openpty()
    os.write(s_pty2, b"Permission denied (publickey,password).\n")
    os.close(s_pty2)
    with patch("moabile.spawn_on_pty", return_value=(fake_denied_proc, p_pty2)), \
         patch("moabile._reap_force"):
        res_denied = await ios_test.open_master("alpine")
        assert "sshd on the phone allows no password" in res_denied

    # IosPanel.tunnel_up pick_port failure and OSError
    with patch.object(ios_test, "pick_port", return_value=False):
        assert await ios_test.tunnel_up() is False
    with patch.object(ios_test, "pick_port", return_value=True), \
         patch("subprocess.Popen", side_effect=OSError("iproxy error")):
        assert await ios_test.tunnel_up() is False

    # IosPanel.tunnel_up tunnel replaced while waiting
    orig_ticks = moabile.TUNNEL_TICKS
    moabile.TUNNEL_TICKS = 1
    fake_tunnel_proc = type("Proc", (), {"pid": None, "poll": lambda s: None})()
    with patch.object(ios_test, "pick_port", return_value=True), \
         patch("subprocess.Popen", return_value=fake_tunnel_proc), \
         patch("moabile.port_listening", return_value=False):
        async def reset_tunnel() -> None:
            await asyncio.sleep(0.02)
            ios_test.tunnel = None
        t1 = asyncio.create_task(ios_test.tunnel_up())
        t2 = asyncio.create_task(reset_tunnel())
        await asyncio.gather(t1, t2)
    moabile.TUNNEL_TICKS = orig_ticks
    ios_test.tunnel = None

    # IosPanel.master_up second check on self.master_said under lock
    ios_test.master = None
    ios_test.master_said = False

    async def _set_said_in_tunnel() -> bool:
        ios_test.master_said = True
        return True

    with patch.object(ios_test, "tunnel_up", side_effect=_set_said_in_tunnel):
        assert await ios_test.master_up() is False
    ios_test.master_said = False

    # IosPanel.as_root & launch with ssh_user == "root"
    ios_test.ssh_user = "root"
    ios_test.package = "com.root.app"
    cmd_r, inp_r = ios_test.as_root("ls")
    assert cmd_r == moabile.IOS_PATH + "ls" and inp_r == b""
    ios_test.run = lambda c, **kw: _async_val((1, "open failed"))
    assert await ios_test.launch_app() is False

    # MOABile.tick & poll with refresh_stats raising Exception
    with patch.object(app_cli, "poll") as mock_p:
        app_cli.tick()
        assert mock_p.called

    app_cli._ticking = True
    await app_cli.poll.__wrapped__(app_cli)
    app_cli._ticking = False

    with patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[dp]), \
         patch.object(dp, "refresh_stats", side_effect=RuntimeError("stats error")), \
         patch.object(app_cli, "refresh_devices", new=lambda: _async_val(None)):
        await app_cli.poll.__wrapped__(app_cli)

    # MOABile.action_rescan while _ticking is True
    app_cli._ticking = True

    async def untick_later() -> None:
        await asyncio.sleep(0.08)
        app_cli._ticking = False

    asyncio.create_task(untick_later())
    ios_rescan = moabile.IosPanel("00008030-0011223344556677", cast(moabile.MOABile, _MiniApp()))
    ios_rescan.root = False
    ios_rescan.master_said = True
    desc_called = False

    async def fake_desc() -> None:
        nonlocal desc_called
        desc_called = True

    ios_rescan.describe = fake_desc  # type: ignore[assignment]
    with patch.object(app_cli, "refresh_devices", new=lambda: _async_val(None)), \
         patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[dp, ios_rescan]), \
         patch.object(dp, "load_packages", new=lambda: _async_val(None)), \
         patch.object(ios_rescan, "load_packages", new=lambda: _async_val(None)), \
         patch.object(app_cli, "sync_sidebar"):
        await app_cli.action_rescan.__wrapped__(app_cli)
    assert desc_called is True
    assert ios_rescan.master_said is False

    # MOABile.open_or_close while serial already in _toggling
    app_cli._toggling.add("test-serial-123")
    await app_cli.open_or_close.__wrapped__(app_cli, "test-serial-123")
    app_cli._toggling.discard("test-serial-123")

    # MOABile.choose_package with no target panel
    with patch.object(app_cli, "target", return_value=None):
        await app_cli.choose_package.__wrapped__(app_cli, "com.test")

    # MOABile.action_frida_client when ensure_frida returns False
    dp.package = "com.test"
    app_cli.push_screen_wait = lambda s: _async_val("")
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(dp, "app_pid", return_value=None), \
         patch.object(dp, "ensure_frida", return_value=False), \
         patch.object(dp, "start_tool") as m_st_fc:
        await app_cli.action_frida_client.__wrapped__(app_cli)
        assert not m_st_fc.called

    # MOABile.action_objection ensure_frida failure and launch timeout
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(dp, "ensure_frida", return_value=False), \
         patch.object(dp, "start_tool") as m_st_ob1:
        dp.package = "com.test"
        await app_cli.action_objection.__wrapped__(app_cli)
        assert not m_st_ob1.called

    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(dp, "ensure_frida", return_value=True), \
         patch.object(dp, "app_pid", return_value=None), \
         patch.object(dp, "launch_app", return_value=True), \
         patch("asyncio.sleep", side_effect=fake_sleep), \
         patch.object(dp, "start_tool") as m_st_ob2:
        dp.package = "com.test"
        await app_cli.action_objection.__wrapped__(app_cli)
        assert not m_st_ob2.called
    dp.package = ""

    # MOABile.action_mirror missing tool and OSError on Popen
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[dp]), \
         patch("shutil.which", return_value=None):
        dp.mirror = None
        app_cli.action_mirror()
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[dp]), \
         patch("shutil.which", return_value="/bin/scrcpy"), \
         patch("subprocess.Popen", side_effect=OSError("popen error")):
        dp.mirror = None
        app_cli.action_mirror()
    mock_popen = MagicMock(pid=None)
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[dp]), \
         patch("shutil.which", return_value="/bin/scrcpy"), \
         patch("subprocess.Popen", return_value=mock_popen):
        dp.mirror = None
        app_cli.action_mirror()
        assert dp.mirror == mock_popen

    # _mirror_worker failure path and dead process path
    with patch.object(dp, "mirror_ready", return_value=(False, "server tweak not found")):
        dp.mirror = None
        await app_cli._mirror_worker(dp)
        assert dp.mirror is None

    mock_dead = MagicMock(pid=None)
    mock_dead.poll.return_value = 1
    mock_dead.returncode = 1
    with patch.object(dp, "mirror_ready", return_value=(True, "")), \
         patch.object(app_cli, "_spawn_mirror", side_effect=lambda p: setattr(p, "mirror", mock_dead) or True):
        await app_cli._mirror_worker(dp)
        assert dp.mirror is None

    # _spawn_mirror without stderr pipe
    mock_pipe_proc = MagicMock(pid=None, stderr=None)
    with patch("subprocess.Popen", return_value=mock_pipe_proc):
        assert app_cli._spawn_mirror(dp) is True

    # _spawn_mirror OSError and failure in worker
    with patch("subprocess.Popen", side_effect=OSError("spawn failed")):
        assert app_cli._spawn_mirror(dp) is False
    with patch.object(dp, "mirror_ready", return_value=(True, "")), \
         patch.object(app_cli, "_spawn_mirror", return_value=False):
        await app_cli._mirror_worker(dp)

    # _mirror_worker with dead process and error log
    def spawn_with_err(p: moabile.DevicePanel) -> bool:
        p.mirror = mock_dead
        p._mirror_err.clear()
        p._mirror_err.append("handshake failed: refused")
        p._mirror_drainer = None
        return True

    with patch.object(dp, "mirror_ready", return_value=(True, "")), \
         patch.object(app_cli, "_spawn_mirror", side_effect=spawn_with_err):
        await app_cli._mirror_worker(dp)
        assert dp.mirror is None

    # action_mirror closing with live mirror process
    dp.mirror = MagicMock()
    dp.mirror.poll.return_value = None
    with patch.object(app_cli, "target", return_value=dp), \
         patch("moabile._reap_force") as mock_reap:
        app_cli.action_mirror()
        assert dp.mirror is None
        assert dp._mirror_drainer is None
        assert mock_reap.called

    # IosPanel.mirror_ready when master is down
    ios_panel = moabile.IosPanel("dummy-udid", app_cli)
    with patch.object(ios_panel, "master_up", return_value=False):
        ready, _ = await ios_panel.mirror_ready()
        assert ready is True

    # _mirror_worker with ioscpy dead process to cover hint
    with patch.object(ios_panel, "mirror_ready", return_value=(True, "")), \
         patch.object(app_cli, "_spawn_mirror", side_effect=lambda p: setattr(p, "mirror", mock_dead) or True):
        await app_cli._mirror_worker(ios_panel)
        assert ios_panel.mirror is None

    # MOABile actions with no target
    with patch.object(app_cli, "target", return_value=None):
        app_cli.action_filter_logs()
        await app_cli.action_install.__wrapped__(app_cli)
        await app_cli.action_save_app.__wrapped__(app_cli)

    with patch.object(app_cli, "target", return_value=dp):
        app_cli.action_filter_logs()

    # MOABile.action_save_app with no package
    with patch.object(app_cli, "target", return_value=dp):
        dp.package = ""
        await app_cli.action_save_app.__wrapped__(app_cli)

    # MOABile.action_quit with panels shutting down
    p_quit_mock = StubPanel("quit-mock", app_cli)
    tp_quit = moabile.TerminalPane(p_quit_mock)
    p_quit_mock.query_one = lambda cls: tp_quit  # type: ignore[assignment]
    quit_sd = AsyncMock(return_value=None)
    p_quit_mock.shutdown = quit_sd  # type: ignore[assignment]
    app_cli.push_screen_wait = lambda s: _async_val(True)
    with patch.object(moabile.MOABile, "panels", new_callable=lambda: property(lambda s: [p_quit_mock])), \
         patch.object(app_cli, "exit") as m_quit_exit:
        await app_cli.action_quit.__wrapped__(app_cli)
        assert quit_sd.await_count == 1 and m_quit_exit.called

    # moabile.main([]) with mocked MOABile.run
    with patch.object(moabile.MOABile, "run", return_value=0):
        assert moabile.main([]) == 0

    # safe_killpg guards
    with patch("os.killpg") as mock_k, patch("os.kill") as mock_kill:
        moabile.safe_killpg(MagicMock(), signal.SIGTERM)
        moabile.safe_killpg(1, signal.SIGTERM)
        moabile.safe_killpg(0, signal.SIGTERM)
        moabile.safe_killpg(-5, signal.SIGTERM)
        moabile.safe_killpg(True, signal.SIGTERM)
        moabile.safe_killpg(None, signal.SIGTERM)
        assert not mock_k.called and not mock_kill.called
        with patch("os.getpgid", return_value=os.getpgrp()):
            moabile.safe_killpg(9999, signal.SIGTERM)
            assert not mock_k.called and mock_kill.called
        mock_kill.reset_mock()
        with patch("os.getpgid", return_value=8888):
            moabile.safe_killpg(9999, signal.SIGTERM)
            assert mock_k.called and not mock_kill.called

    # reap on MagicMock or None
    with patch("os.killpg") as mock_k:
        moabile.reap(None)
        m_proc = MagicMock()
        m_proc.poll.return_value = None
        moabile.reap(m_proc)
        assert not mock_k.called

    # safe_killpg(os.getpid()), help_has timeout, purge_all_client_venvs OSError/symlink
    moabile.safe_killpg(os.getpid(), signal.SIGTERM)
    with patch("moabile.sh", new=lambda *a, **kw: _async_val((124, "timed out"))):
        assert await moabile.help_has("timedout_tool", "--flag") is False
        assert ("timedout_tool", "--flag") not in moabile._HELP
    fake_cache = type("BadCache", (), {
        "is_dir": staticmethod(lambda: True),
        "iterdir": staticmethod(lambda: (_ for _ in ()).throw(OSError("perm"))),
    })()
    with patch.object(moabile, "CLIENTS_CACHE", fake_cache):
        assert await moabile.purge_all_client_venvs() == 0

    # unpack_deb negative/oversized ar member, dot entry, and symlink escape
    bad_ar = TMP / "bad_ar.deb"
    bad_ar.write_bytes(b"!<arch>\n" + f"{'data.tar':<16}{'0':<12}{'0':<6}{'0':<6}{'100644':<8}{'-5':<10}".encode() + b"`\n")
    try:
        moabile.unpack_deb(bad_ar, TMP / "bad_ar_out")
        raise AssertionError("negative size unpacked")
    except ValueError:
        pass
    bad_ar.unlink(missing_ok=True)
    dot_tar = io.BytesIO()
    with tarfile.open(fileobj=dot_tar, mode="w") as tar:
        ti_dot = tarfile.TarInfo(".")
        ti_dot.size = 2
        tar.addfile(ti_dot, io.BytesIO(b"hi"))
        ti_esc = tarfile.TarInfo("sub/file")
        ti_esc.size = 2
        tar.addfile(ti_esc, io.BytesIO(b"hi"))
        ti_nested = tarfile.TarInfo("sub/newdir/file")
        ti_nested.size = 2
        tar.addfile(ti_nested, io.BytesIO(b"hi"))
        ti_link = tarfile.TarInfo("linkfile")
        ti_link.size = 3
        tar.addfile(ti_link, io.BytesIO(b"bad"))
    dot_deb = TMP / "dot_esc.deb"
    dot_deb.write_bytes(b"!<arch>\n" + ar_member("data.tar", dot_tar.getvalue()))
    esc_out = TMP / "esc_out"
    esc_outside = TMP / "esc_outside"
    esc_outside.mkdir(exist_ok=True)
    esc_out.mkdir(exist_ok=True)
    (esc_out / "sub").symlink_to(esc_outside)
    (esc_out / "linkfile").symlink_to(esc_outside / "pwn")
    assert moabile.unpack_deb(dot_deb, esc_out) == []
    assert not (esc_outside / "newdir").exists()
    assert not (esc_outside / "pwn").exists()
    dot_deb.unlink(missing_ok=True)
    shutil.rmtree(esc_out, ignore_errors=True)
    shutil.rmtree(esc_outside, ignore_errors=True)

    # sh and cat_out CancelledError cleanup + spawn_on_pty ValueError
    def _cancel_coro(coro, *args, **kwargs):
        coro.close()
        raise asyncio.CancelledError

    with patch("asyncio.wait_for", side_effect=_cancel_coro):
        try:
            await moabile.sh("sleep", "1")
        except asyncio.CancelledError:
            pass
        try:
            await ap.cat_out("/remote/x", str(TMP / "cat_cancel"))
        except asyncio.CancelledError:
            pass
    with patch("subprocess.Popen", side_effect=ValueError("nul byte")):
        try:
            moabile.spawn_on_pty(["bad\x00cmd"])
        except ValueError:
            pass

    # DeviceList._safe_path, HostList.up on relative path, DevicePanel.push_as_root empty name
    assert moabile.DeviceList._safe_path("-flag") == "./-flag"
    hl_rel = moabile.HostList(".")
    hl_rel.query_one = lambda *a, **kw: type("FakeInp", (), {"value": ""})()  # type: ignore[assignment]
    hl_rel.reload = lambda: None  # type: ignore[assignment]
    hl_rel.up()
    assert Path(hl_rel.path).is_absolute()
    assert await dp.push_as_root("", "/remote") == (1, "invalid path")

    # parse_codeshare leading dash and .. rejection
    assert moabile.parse_codeshare('<article><h2><a href="/@-bad/proj/">t</a></h2></article>')[0] == []
    assert moabile.parse_codeshare('<article><h2><a href="/@a..b/proj/">t</a></h2></article>')[0] == []

    # IosPanel set_login, IPv6 host handling, pull, clear_app_data guards, stats rc!=0
    failed_msgs: list[str] = []
    ios_test.fail = failed_msgs.append  # type: ignore[method-assign]
    before_login = (ios_test.ssh_user, ios_test.ssh_host, ios_test.ssh_port)
    for bad_login in (
        "-bad@127.0.0.1:22",
        "mobile@127.0.0.1:0",
        "mobile@[bad]:22",
        "mobile@a:b:22",
        "mobile@[fe80::1%eth0 -oBad]:22",
    ):
        ios_test.mob.push_screen_wait = lambda s, val=bad_login: _async_val(val)  # type: ignore[assignment,misc]
        await ios_test.set_login()
        assert (ios_test.ssh_user, ios_test.ssh_host, ios_test.ssh_port) == before_login
    assert len(failed_msgs) == 5, failed_msgs
    ios_test.fail = moabile.IosPanel.fail.__get__(ios_test, moabile.IosPanel)  # type: ignore[method-assign]
    saved_login = (ios_test.ssh_user, ios_test.ssh_host, ios_test.ssh_port)
    seen_prompts: list[str] = []
    scp_dests: list[str] = []

    async def _cap_prompt(s: object) -> str:
        if isinstance(s, moabile.AskScreen):
            seen_prompts.append(s.value)
        return "mobile@[::1]:2222" if len(seen_prompts) == 1 else ""

    ios_test.mob.push_screen_wait = _cap_prompt
    with patch.object(ios_test, "drop_tunnel", new=lambda: _async_val(None)), \
         patch.object(ios_test, "load", new=lambda: _async_val(None)):
        await ios_test.set_login()
        assert ios_test.ssh_host == "::1" and ios_test.ssh_port == 2222
        assert ios_test.ssh_argv("id")[-2:] == ["mobile@::1", "id"]
        with patch.object(ios_test, "master_up", new=AsyncMock(return_value=True)), \
             patch("moabile.sh", new=lambda *a, **kw: (scp_dests.append(str(a[-1])), _async_val((0, "ok")))[1]):
            await ios_test.copy_in("/tmp/f", "/remote/f")
        assert scp_dests == ["mobile@[::1]:/remote/f"], scp_dests
        await ios_test.set_login()
        assert seen_prompts[-1] == "mobile@[::1]:2222", seen_prompts
    ios_test.ssh_user, ios_test.ssh_host, ios_test.ssh_port = saved_login

    assert await ios_test.pull("/", str(TMP)) == (1, "invalid path")
    ios_test.package = "com.bad.app"
    ios_test.proc_name = "../../etc"
    ios_test.app_pid = lambda: _async_val(None)
    ios_test.bundle_dir = lambda **_kw: _async_val("")
    ios_test.data_dir = lambda **_kw: _async_val("/etc/passwd")
    ios_test.all_data_dirs = lambda **_kw: _async_val(["/var/mobile/Containers/Data/Application/.."])
    ios_test.app_group_dirs = lambda **_kw: _async_val([])
    wipe_cmds: list[str] = []
    ios_test.run = lambda cmd, *a, **kw: (wipe_cmds.append(cmd), _async_val((0, "ok")))[1]  # type: ignore[assignment]
    assert await ios_test.clear_app_data() is False
    assert not wipe_cmds, wipe_cmds
    ios_test.all_data_dirs = moabile.IosPanel.all_data_dirs.__get__(ios_test, moabile.IosPanel)
    ios_test.stats = moabile.IosPanel.stats.__get__(ios_test, moabile.IosPanel)
    ios_test._batt_due = 0
    with patch("moabile.sh", new=lambda *a, **kw: _async_val((1, "99"))), \
         patch.object(ios_test, "run", new=lambda *a, **kw: _async_val((0, "@load\n0.1\n@mem\n@ip\n@ps\n"))):
        st = await ios_test.stats()
        assert st["batt"] == "?"

    # MOABile main strict args, attached error retention, toggle unknown, action_quit _quitting
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        assert moabile.main(["--bogus", "-V"]) == 2
    app_cli.ready = ["android", "ios"]
    app_cli.kinds = {"emu-1": "android", "ios-1": "ios"}
    app_cli.waiting = [("emu-w", "offline")]
    with patch("moabile.sh", new=lambda *a, **kw: _async_val((1, "err"))):
        f_ret, w_ret = await app_cli.attached()
        assert f_ret == {"emu-1": "android", "ios-1": "ios"} and w_ret == [("emu-w", "offline")]
    await app_cli.toggle_panel("unknown-serial")
    app_cli._quitting = True
    await app_cli.action_quit.__wrapped__(app_cli)
    app_cli._quitting = False

    # 100% branch coverage for client venvs, panes, streams, android/ios guards & app races
    with patch.object(
        moabile, "CLIENTS_CACHE",
        type("NoDirCache", (), {"is_dir": staticmethod(lambda: False)})(),
    ):
        assert await moabile.purge_all_client_venvs() == 0

    venv_root = TMP / "clients_cancel"
    with patch.object(moabile, "CLIENTS_CACHE", venv_root), \
         patch("shutil.which", return_value=None):
        vdir_target = venv_root / "frida-99.9"

        async def _venv_cancel(*a: object, **kw: object) -> tuple[int, str]:
            vdir_target.mkdir(parents=True, exist_ok=True)
            raise asyncio.CancelledError

        with patch("moabile.sh", side_effect=_venv_cancel):
            try:
                await moabile.ensure_client_venv("99.9")
            except asyncio.CancelledError:
                pass
        assert not vdir_target.exists()
    moabile._CLIENT_LOCKS.pop("99.9", None)
    shutil.rmtree(venv_root, ignore_errors=True)

    fs_busy = moabile.FilesScreen(dp)
    fs_busy._busy = True
    await fs_busy.transfer.__wrapped__(fs_busy, "push", "x")

    dp_cov = moabile.DevicePanel("cov-serial", app_cli)
    tp_cov = moabile.TerminalPane(dp_cov)
    dp_cov.query_one = lambda *a, **kw: tp_cov  # type: ignore[assignment]
    assert dp_cov.term is tp_cov

    def _no_matches(*a: object, **kw: object) -> object:
        raise moabile.NoMatches("none")

    dp_cov.query_one = _no_matches  # type: ignore[assignment]
    assert dp_cov.panes == []
    dp_cov.select_pane(tp_cov)
    dp_cov.cycle_pane(1)

    fake_stream_proc = type("Proc", (), {
        "pid": None,
        "returncode": None,
        "wait": lambda s: _async_val(None),
        "stdout": type("Out", (), {
            "read": lambda s, n=65536: (_ for _ in ()).throw(asyncio.CancelledError()),
        })(),
    })()

    async def _create_fake_stream(*a: object, **kw: object) -> object:
        return fake_stream_proc

    with patch("asyncio.create_subprocess_exec", side_effect=_create_fake_stream):
        await dp_cov._stream.__wrapped__(dp_cov, "logcat", ("echo", "hi"))
        dp_cov.set_interval = lambda *a, **kw: type("T", (), {"stop": lambda s: None})()  # type: ignore[assignment]
        dp_cov.refresh_stats = lambda: _async_val(None)  # type: ignore[assignment]
        with patch.object(
            moabile.DevicePanel, "is_attached", new_callable=PropertyMock, return_value=True,
        ):
            # Missing #tabs-{uid} aborts cleanly without registering stream
            await dp_cov._stream.__wrapped__(dp_cov, "logcat", ("echo", "hi"))
            assert "logcat" not in dp_cov.streams
            dummy_tabs = type("DummyTabs", (), {
                "query": lambda s, *ca, **ckw: [],
                "remove_children": lambda s: None,
                "mount": lambda s, *ca, **ckw: None,
            })()
            dp_cov.query_one = lambda sel, *a, **kw: (  # type: ignore[assignment]
                dummy_tabs if str(sel).startswith("#tabs-") else _no_matches()
            )
            dp_cov.mount = lambda *a, **kw: None  # type: ignore[assignment]
            dp_cov._pane_started = lambda *a, **kw: None  # type: ignore[assignment]
            try:
                await dp_cov._stream.__wrapped__(dp_cov, "logcat", ("echo", "hi"))
            except asyncio.CancelledError:
                pass
    dp_cov.query_one = _no_matches  # type: ignore[assignment]
    dp_cov.stop_stream("logcat")
    dp_cov.streams["orphan"] = type("Dead", (), {"pid": None, "kill": lambda s: None})()
    await dp_cov.shutdown()
    dp_cov.streams.clear()

    sp_stale = moabile.StreamPane(dp_cov, "stale", "stale")
    dp_cov.stream_panes["stale"] = sp_stale
    with patch.object(
        moabile.DevicePanel, "is_attached", new_callable=PropertyMock, return_value=True,
    ), patch.object(dp_cov, "_stream"):
        dp_cov.start_stream("stale", "echo")
    dp_cov.starting.clear()

    # NavListView empty & narrow-height edge cases
    nav_empty = moabile.NavListView()
    nav_empty.action_cursor_page_down()
    assert nav_empty.index is None
    assert nav_empty._page_step() == 1

    fail_cat_proc = type("Proc", (), {
        "pid": None,
        "returncode": 1,
        "wait": lambda s: _async_val(None),
        "communicate": lambda s: _async_val((b"", b"denied")),
    })()

    async def _create_fail_cat(*a: object, **kw: object) -> object:
        return fail_cat_proc

    with patch.object(ap, "su", new=lambda *a, **kw: _async_val((0, ""))), \
         patch("asyncio.create_subprocess_exec", side_effect=_create_fail_cat):
        rc_cat, out_cat = await ap.cat_out("/data/locked", str(TMP / "cat_locked"))
        assert rc_cat == 1 and "denied" in out_cat

    ap_empty = moabile.AndroidPanel("emu-empty", app_cli)
    ap_empty.package = ""
    assert await ap_empty.existing_exports(str(TMP)) == []
    await ap_empty.save_app(str(TMP))
    assert await ap_empty.app_pid() is None
    assert await ap_empty.launch_app() is False

    r_pipe, w_pipe = os.pipe()
    os.close(w_pipe)
    ios_test.master_fd = r_pipe
    ios_test._drain_master()
    ios_test.master_fd = None
    os.close(r_pipe)

    async def _alive_bumps_gen() -> bool:
        ios_test._conn_gen += 1
        return True

    p_pty3, s_pty3 = moabile.pty.openpty()
    os.close(s_pty3)
    with patch("moabile.spawn_on_pty", return_value=(fake_pty_proc, p_pty3)), \
         patch("moabile.echo_off", return_value=True), \
         patch.object(ios_test, "master_alive", side_effect=_alive_bumps_gen), \
         patch("moabile._reap_force"):
        assert await ios_test.open_master("alpine") == "ssh cancelled"

    ios_net = moabile.IosPanel("ios-net", app_cli)
    ios_net.ssh_host = "192.168.1.99"
    assert await ios_net.tunnel_up() is True
    ios_net.ssh_host = "127.0.0.1"
    ios_net.tunnel = None

    async def _iproxy_bumps_gen(port: int, serial: str) -> list[str]:
        ios_net._conn_gen += 1
        return ["iproxy"]

    with patch.object(ios_net, "pick_port", return_value=True), \
         patch("moabile.iproxy_argv", side_effect=_iproxy_bumps_gen):
        assert await ios_net.tunnel_up() is False

    assert app_cli._base_screen() is None
    app_cli._update_layout_responsiveness()
    app_cli._update_package_list_height()
    app_cli.render_device_rows()
    app_cli.mark_active()
    app_cli.action_panel()
    app_cli.sync_sidebar()
    app_cli.show_packages("")

    app_cli.ready = ["android"]
    with patch("moabile.sh", new=lambda *a, **kw: _async_val((0, "List of devices attached\nbad;id\tdevice\n"))):
        f_bad, _ = await app_cli.attached()
        assert f_bad == {}

    dp.package = "com.test"
    dp.stop_stream = lambda s: False
    dp.app_pid = lambda: _async_val(None)
    dp.ensure_frida = lambda: _async_val(True)
    dp.launch_app = lambda: _async_val(True)
    app_cli.push_screen_wait = lambda s: _async_val("")
    attached_seq: list[bool] = []
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(app_cli, "_still_attached", side_effect=lambda p: attached_seq.pop(0)), \
         patch.object(dp, "start_tool") as m_st_det, \
         patch.object(dp, "start_stream") as m_ss_det:
        attached_seq[:] = [False]
        await app_cli.action_frida_client.__wrapped__(app_cli)
        dp.app_pid = lambda: _async_val("123")
        app_cli.push_screen_wait = lambda s: _async_val(True)
        attached_seq[:] = [True, False]
        await app_cli.action_frida_client.__wrapped__(app_cli)
        dp.app_pid = lambda: _async_val(None)
        app_cli.push_screen_wait = lambda s: _async_val("")
        attached_seq[:] = [True, False]
        await app_cli.action_objection.__wrapped__(app_cli)
        attached_seq[:] = [True, True, False]
        await app_cli.action_objection.__wrapped__(app_cli)
        assert not m_st_det.called and not m_ss_det.called

    dp._mirror_starting = True
    await app_cli._mirror_worker(dp)
    with patch.object(app_cli, "target", return_value=dp):
        dp.mirror = None
        app_cli.action_mirror()
    dp._mirror_starting = False

    dp._log_busy = True
    with patch.object(app_cli, "target", return_value=dp):
        await app_cli.action_log.__wrapped__(app_cli)
    dp._log_busy = False
    with patch.object(app_cli, "target", return_value=dp), \
         patch.object(app_cli, "_still_attached", side_effect=lambda p: attached_seq.pop(0)), \
         patch.object(dp, "start_stream") as m_log_det:
        attached_seq[:] = [False]
        await app_cli.action_log.__wrapped__(app_cli)
        dp.app_pid = lambda: _async_val("123")
        app_cli.push_screen_wait = lambda s: _async_val(True)
        attached_seq[:] = [True, False]
        await app_cli.action_log.__wrapped__(app_cli)
        assert not m_log_det.called
    dp.package = ""

    active_app.reset(active_token)
    print("PASS edge cases: error paths, base classes, and process boundaries")


def _make_tar(entries: list[Any]) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        for entry in entries:
            if len(entry) == 4:
                name, payload, typ, link = entry
                mode = 0o644
            else:
                name, payload, typ, link, mode = entry
            ti = tarfile.TarInfo(name)
            ti.type = typ.encode("ascii") if isinstance(typ, str) else typ
            ti.mode = mode
            ti.linkname = link
            if ti.type == tarfile.REGTYPE:
                ti.size = len(payload)
                tf.addfile(ti, io.BytesIO(payload))
            else:
                tf.addfile(ti)
    return buf.getvalue()


def _run_sh(cmd: str, env: dict[str, str] | None = None) -> tuple[int, str, str]:
    res = subprocess.run(
        ["/bin/sh", "-c", cmd], check=False, env=env, capture_output=True, text=True,
    )
    return res.returncode, res.stdout, res.stderr


async def test_audit_regressions() -> None:
    """Targeted regression tests for security, scale, bug, and lean audit fixes."""
    from textual._context import active_app

    mini_app = _MiniApp()

    # 1. pyproject.toml uses dynamic version synced to moabile.VERSION
    pyproject_txt = (STARTED_IN / "pyproject.toml").read_text()
    assert 'dynamic = ["version"]' in pyproject_txt
    assert 'version = {attr = "moabile.VERSION"}' in pyproject_txt
    assert not re.search(r'(?m)^version\s*=\s*"', pyproject_txt)

    # 2. ensure_client_objection, _resolve_client_cmd, purge_all_client_venvs, _local_frida_version
    ver_obj = "77.77.77"
    v_obj = moabile.client_venv_dir(ver_obj)
    shutil.rmtree(v_obj, ignore_errors=True)
    f_obj = moabile.client_frida_bin(ver_obj)
    o_obj = moabile.client_objection_bin(ver_obj)
    try:
        assert await moabile.ensure_client_objection(ver_obj) is None
        f_obj.parent.mkdir(parents=True, exist_ok=True)
        f_obj.touch()
        (v_obj / ".ready").write_text(f"{ver_obj}\n")
        o_obj.touch()
        assert await moabile.ensure_client_objection(ver_obj) == o_obj
        o_obj.unlink()

        async def _fake_obj_sh(*args: object, **_kw: object) -> tuple[int, str]:
            if "--version" in args:
                return 0, "77.77.77"
            o_obj.touch()
            return 0, "installed"

        with patch("moabile.sh", side_effect=_fake_obj_sh):
            assert await moabile.ensure_client_objection(ver_obj) == o_obj

        o_obj.unlink()
        obj_logs: list[str] = []
        with patch("moabile.sh", return_value=(1, "pip conflict")):
            assert await moabile.ensure_client_objection(ver_obj, obj_logs.append) is None
        assert obj_logs and "failed to install objection" in obj_logs[0]

        dp_obj = StubPanel("obj-1", cast(moabile.MOABile, mini_app))
        dp_obj.frida_version = ver_obj

        async def _make_obj(*_a: object) -> Path:
            o_obj.touch()
            return o_obj

        with patch.object(dp_obj, "_local_frida_version", return_value=(None, "err")), \
             patch("moabile.ensure_client_venv", return_value=f_obj), \
             patch("moabile.ensure_client_objection", side_effect=_make_obj):
            assert await dp_obj.get_objection_cmd() == str(o_obj)

        with patch("moabile.sh", return_value=(1, "16.5.9")), \
             patch.object(dp_obj, "run", return_value=(1, "16.0.0")):
            assert await dp_obj._local_frida_version() == (None, "16.5.9")
            await dp_obj.warn_drift()

        # purge_all_client_venvs accurate deleted count when one rmtree fails
        d_keep = moabile.client_venv_dir("77.77.78")
        d_keep.mkdir(parents=True, exist_ok=True)
        orig_rmtree = shutil.rmtree
        with patch(
            "shutil.rmtree",
            side_effect=lambda p, **kw: None if Path(p) == d_keep else orig_rmtree(p, **kw),
        ):
            assert await moabile.purge_all_client_venvs() == 1
        orig_rmtree(d_keep, ignore_errors=True)
    finally:
        shutil.rmtree(v_obj, ignore_errors=True)

    # 3. _extract_tar_safe, _pull_tar_stream, _zip_dir_preserving_symlinks, IosPanel.pull cancel
    bad_trav = TMP / "tar_trav"
    try:
        with tarfile.open(
            fileobj=io.BytesIO(_make_tar([("../evil", b"x", "0", "")])), mode="r:",
        ) as tf:
            try:
                moabile._extract_tar_safe(tf, bad_trav)
                raise AssertionError("expected ValueError for traversal")
            except ValueError:
                pass
        (TMP / "outside_dir").mkdir(exist_ok=True)
        bad_trav.mkdir(exist_ok=True)
        (bad_trav / "linkdir").symlink_to(TMP / "outside_dir")
        with tarfile.open(
            fileobj=io.BytesIO(_make_tar([("linkdir/pwn", b"x", "0", "")])), mode="r:",
        ) as tf:
            try:
                moabile._extract_tar_safe(tf, bad_trav)
                raise AssertionError("expected ValueError for symlink parent")
            except ValueError:
                pass
    finally:
        shutil.rmtree(bad_trav, ignore_errors=True)
        shutil.rmtree(TMP / "outside_dir", ignore_errors=True)

    safe_dest = TMP / "tar_safe"
    try:
        safe_dest.mkdir()
        (safe_dest / "old_dir").symlink_to("sub")
        (safe_dest / "file_was_sym").symlink_to("sub")
        (safe_dest / "sym_replace").symlink_to("other")
        raw_tar = _make_tar([
            (".", b"", "5", ""),
            ("old_dir", b"", "5", ""),
            ("file_was_sym", b"fresh", "0", ""),
            ("sub/item.txt", b"ok", "0", ""),
            ("sym_replace", b"", "2", "sub/item.txt"),
            ("abs_sym", b"", "2", "/etc/passwd"),
            ("fifo_node", b"", "6", ""),
        ])
        with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as tf:
            moabile._extract_tar_safe(tf, safe_dest)
        assert (safe_dest / "file_was_sym").read_bytes() == b"fresh"
        assert (safe_dest / "sym_replace").is_symlink()
        assert not (safe_dest / "abs_sym").exists() and not (safe_dest / "abs_sym").is_symlink()
        assert not (safe_dest / "fifo_node").exists()
    finally:
        shutil.rmtree(safe_dest, ignore_errors=True)

    holder_p: list[subprocess.Popen[bytes]] = []
    assert moabile._pull_tar_stream(
        ["/nonexistent_ssh_cmd_xyz"], b"", TMP, 5, holder_p,
    )[0] == 1
    assert "timed out" in moabile._pull_tar_stream(
        [sys.executable, "-c", "import time; time.sleep(2)"], b"", TMP, 0.05, [],
    )[1]
    assert moabile._pull_tar_stream(
        [
            sys.executable, "-c",
            ("import sys; sys.stderr.buffer.write(b'E' * 70000); "
             "sys.stdout.buffer.write(b'not-a-tar-stream')"),
        ],
        b"", TMP, 5, [],
    )[0] == 1
    rc_nz, out_nz = moabile._pull_tar_stream(
        [
            sys.executable, "-c",
            ("import sys, tarfile, io; b = io.BytesIO(); "
             "tarfile.open(fileobj=b, mode='w').close(); "
             "sys.stdout.buffer.write(b.getvalue()); sys.exit(2)"),
        ],
        b"", TMP, 5, [],
    )
    assert rc_nz == 1 and out_nz == "pull failed"

    z_src = TMP / "zip_src"
    z_out = TMP / "preserved.zip"
    try:
        z_src.mkdir()
        (z_src / "bin").write_text("hello")
        (z_src / "link").symlink_to("bin")
        moabile._zip_dir_preserving_symlinks(z_src, z_out)
        with zipfile.ZipFile(z_out) as zf:
            zi = zf.getinfo("link")
            assert stat.S_ISLNK(zi.external_attr >> 16)
            assert zf.read("link") == b"bin"
    finally:
        shutil.rmtree(z_src, ignore_errors=True)
        z_out.unlink(missing_ok=True)

    # 4. _drain_pipe_lines
    pbuf: moabile.deque[str] = moabile.deque(maxlen=4)
    moabile._drain_pipe_lines(None, pbuf)
    moabile._drain_pipe_lines(io.BytesIO(b"\n err1 \n"), pbuf)
    assert list(pbuf) == ["err1"]

    class _ErrPipe:
        def __iter__(self) -> "_ErrPipe":
            return self

        def __next__(self) -> bytes:
            raise OSError("broken pipe")

        def close(self) -> None:
            pass

    moabile._drain_pipe_lines(cast(Any, _ErrPipe()), pbuf)

    # 5. TerminalPane _write_pty/_flush_pty backpressure, OSError, styles cap, _finish_eof
    dp_t = StubPanel("term-reg", cast(moabile.MOABile, mini_app))
    tp_r = moabile.TerminalPane(dp_t)
    tp_r._write_pty(b"")
    tp_r._flush_pty()
    fake_loop = MagicMock()
    tp_r.fd = 99
    write_step = 0

    def _mock_os_write(_fd: int, data: bytes | bytearray) -> int:
        nonlocal write_step
        write_step += 1
        if write_step == 1:
            return 4
        if write_step == 2:
            raise BlockingIOError()
        return len(data)

    with patch("asyncio.get_running_loop", return_value=fake_loop), \
         patch("os.write", side_effect=_mock_os_write):
        tp_r._write_pty(b"0123456789")
        assert tp_r._writing is True and bytes(tp_r._write_buf) == b"456789"
        tp_r._flush_pty()
        assert tp_r._writing is False and len(tp_r._write_buf) == 0
    with patch("os.write", side_effect=OSError("EIO")):
        tp_r._write_pty(b"fail")
        assert len(tp_r._write_buf) == 0
    tp_r.fd = None

    tp_r.vt = moabile.pyte.HistoryScreen(20, 5, history=100)
    tp_r.stream = moabile.pyte.ByteStream(tp_r.vt)
    tp_r.stream.feed(b"hello\n")
    tp_r._styles = {(str(i), "default", False, False, False, False): moabile.Style()
                    for i in range(4096)}
    tp_r.render()
    assert len(tp_r._styles) < 4096

    # stale gen in _finish_eof & BlockingIOError in _readable
    tp_r._spawn_gen = 5
    tp_r._finish_eof(gen=4)
    assert tp_r.vt is not None
    tp_r.fd = 99
    with patch("os.read", side_effect=BlockingIOError()):
        tp_r._readable()
    tp_r.fd = None

    # 6. DevicePanel._choose_frida_version, download lock race, _stream clean EOF, _pane_closed
    dp_r = StubPanel("dp-reg", cast(moabile.MOABile, mini_app))
    with patch.object(dp_r, "server_bytes", return_value=1024), \
         patch.object(mini_app, "push_screen_wait", return_value=True), \
         patch.object(moabile.DevicePanel, "still_attached",
                      new_callable=PropertyMock, side_effect=[True, False]):
        assert await dp_r._choose_frida_version("16.5.9", "arm64") is None

    dl_path = TMP / "dl_race.bin"
    dl_path.write_bytes(b"X" * moabile.MIN_SERVER_BYTES)
    assert await dp_r.download("https://example.invalid/bin", dl_path) is True
    dl_path.unlink(missing_ok=True)

    # Secondary TerminalPane cleaned by _pane_closed when no pane is live
    t_keep = moabile.TerminalPane(dp_r, "t-keep")
    t_extra = moabile.TerminalPane(dp_r, "t-extra")
    t_extra.fd = 999
    dp_r._panes = [t_keep, t_extra]
    with patch("os.close"):
        dp_r._pane_closed(t_keep)
    assert t_extra.fd is None and dp_r._panes == [t_keep]

    # 7. AndroidPanel cat_out, check_art_module, clear_app_data su retry
    ap_r = moabile.AndroidPanel("emu-reg", cast(moabile.MOABile, mini_app))
    ap_r.root = True
    assert await ap_r.cat_out("", str(TMP)) == (1, "invalid path")
    assert await ap_r.cat_out("/dir/..", str(TMP)) == (1, "invalid path")
    with patch.object(ap_r, "su", return_value=(1, "Permission denied")):
        assert (await ap_r.cat_out("/data/secret", str(TMP)))[0] == 1

    ok_empty_proc = type("Proc", (), {
        "pid": None, "returncode": 0,
        "wait": lambda s: _async_val(None),
        "communicate": lambda s: _async_val((b"", b"err")),
    })()
    with patch.object(ap_r, "su", new=AsyncMock(return_value=(0, ""))), \
         patch("asyncio.create_subprocess_exec", new=AsyncMock(return_value=ok_empty_proc)):
        assert (await ap_r.cat_out("/data/empty", str(TMP / "empty_dest")))[0] == 1

    cancel_cat_proc = type("Proc", (), {
        "pid": 2222, "returncode": None,
        "wait": lambda s: _async_val(None),
        "communicate": lambda s: _async_val((b"", b"")),
    })()

    async def _raise_cat_cancel(fut: object, timeout: object = None) -> object:
        if asyncio.iscoroutine(fut):
            fut.close()
        raise asyncio.CancelledError()

    with patch.object(ap_r, "su", new=AsyncMock(return_value=(0, ""))), \
         patch("asyncio.create_subprocess_exec", new=AsyncMock(return_value=cancel_cat_proc)), \
         patch("asyncio.wait_for", side_effect=_raise_cat_cancel), \
         patch("moabile.safe_killpg") as m_cat_kill:
        try:
            await ap_r.cat_out("/data/cancel", str(TMP / "cancel_dest"))
            raise AssertionError("expected CancelledError")
        except asyncio.CancelledError:
            assert m_cat_kill.called

    with patch.object(ap_r, "detect_art_update", return_value=True), \
         patch.object(mini_app, "push_screen_wait", return_value=True), \
         patch.object(moabile.DevicePanel, "still_attached",
                      new_callable=PropertyMock, side_effect=[True, False]):
        ap_r._art_warned = False
        assert await ap_r.check_art_module() is False

    su_clear_calls: list[str] = []

    async def _fake_su_clear_adb(*args: object, **_kw: object) -> tuple[int, str]:
        s = " ".join(str(a) for a in args)
        su_clear_calls.append(s)
        if "su" in args:
            return 0, "Success"
        return 0, "Failed"

    ap_r.package = "com.example.retry"
    ap_r.adb = _fake_su_clear_adb
    assert await ap_r.clear_app_data() is True
    assert any("su -c" in c for c in su_clear_calls)

    # 8. IosPanel control_path squatting / chmod / OSError, _drain_master, pull cancel,
    #    stats lock fast-return, address @no_ip_tool, package_chosen swap, set_login detach,
    #    server_files incomplete cache dirs (keep .deb)
    ios_r = moabile.IosPanel("ios-reg", cast(moabile.MOABile, mini_app))
    ios_r.ssh_host = "fe80::1%en0"
    ios_r.ssh_port = 2222
    assert len(Path(ios_r.control_path()).name) == 16

    d_base = Path(tempfile.gettempdir()) / f"moabile-{os.getuid()}"
    # Simulate wrong-uid directory -> fallback mkdtemp -> cleaned by drop_tunnel
    fake_stat_bad = os.stat_result((stat.S_IFDIR | 0o700, 0, 0, 0, os.getuid() + 999, 0, 0, 0, 0, 0))
    orig_lstat = Path.lstat
    with patch.object(Path, "lstat", return_value=fake_stat_bad):
        cp_fb = ios_r.control_path()
        assert ios_r._ssh_fallback_dir is not None and cp_fb.startswith(str(ios_r._ssh_fallback_dir))
        assert ios_r.control_path().startswith(str(ios_r._ssh_fallback_dir))
    fb_dir = ios_r._ssh_fallback_dir
    await ios_r.drop_tunnel()
    assert ios_r._ssh_fallback_dir is None and fb_dir is not None and not fb_dir.exists()

    # Loose mode -> chmod succeeds -> returns d_base; stubborn mode -> returns None; OSError -> None
    loose_stat = os.stat_result((stat.S_IFDIR | 0o755, 0, 0, 0, os.getuid(), 0, 0, 0, 0, 0))
    tight_stat = os.stat_result((stat.S_IFDIR | 0o700, 0, 0, 0, os.getuid(), 0, 0, 0, 0, 0))
    with patch.object(Path, "lstat", side_effect=[loose_stat, tight_stat]), \
         patch("os.chmod") as m_chmod:
        assert ios_r._verified_sock_dir(d_base) == d_base and m_chmod.called
    with patch.object(Path, "lstat", side_effect=[loose_stat, loose_stat]), \
         patch("os.chmod"):
        assert ios_r._verified_sock_dir(d_base) is None
    with patch.object(Path, "lstat", side_effect=OSError("stat fail")):
        assert ios_r._verified_sock_dir(d_base) is None
    _ = orig_lstat

    # _drain_master BlockingIOError & OSError(EIO)
    ios_r.master_fd = 101
    with patch("os.read", side_effect=BlockingIOError()):
        ios_r._drain_master()
    with patch("os.read", side_effect=OSError("EIO")), \
         patch("asyncio.get_running_loop", return_value=MagicMock()):
        ios_r._drain_master()
    ios_r.master_fd = None

    # master_up detach / conn_gen bump after AskScreen
    ios_r.master = None
    ios_r.master_said = False

    async def _ask_bumps_gen(_scr: object) -> str:
        ios_r._conn_gen += 1
        return "newpw"

    with patch.object(ios_r, "tunnel_up", return_value=True), \
         patch.object(ios_r, "open_master", return_value="Permission denied"), \
         patch.object(mini_app, "push_screen_wait", side_effect=_ask_bumps_gen):
        assert await ios_r.master_up() is False

    # stats fast return under master_lock
    async with ios_r.master_lock:
        fast_st = await ios_r.stats()
        assert fast_st["load"] == "?" and fast_st["ip"] == "?"

    # address @no_ip_tool sets _no_ip_tool
    ios_r.ssh_host = "127.0.0.1"
    ios_r._no_ip_tool = False
    with patch.object(ios_r, "wifi_address", return_value=None):
        assert await ios_r.address({"ip": [], "no_ip_tool": []}) == "usb"
        assert ios_r._no_ip_tool is True

    # bundle_dir("") falsy target, package_chosen mid-flight swap, set_login detach
    ios_r.package = ""
    assert await ios_r.bundle_dir() == ""
    ios_r.package = "com.swap.first"

    async def _swap_pkg_on_bundle(**_kw: object) -> str:
        ios_r.package = "com.swap.second"
        return "/Applications/Swap.app"

    with patch.object(ios_r, "bundle_dir", side_effect=_swap_pkg_on_bundle):
        await ios_r.package_chosen()
        assert ios_r.proc_bundle == ""

    with patch.object(mini_app, "push_screen_wait", new=AsyncMock(return_value="mobile@127.0.0.1:22")), \
         patch.object(ios_r, "drop_tunnel", new=AsyncMock(return_value=None)), \
         patch.object(moabile.DevicePanel, "still_attached",
                      new_callable=PropertyMock, side_effect=[True, False]):
        await ios_r.set_login()

    # IosPanel.pull cancellation kills holder process group
    cancel_proc = MagicMock(pid=54321)

    def _pull_cancel(
        _argv: object, _feed: object, _dest: object, _to: object,
        holder: list[object],
    ) -> tuple[int, str]:
        holder.append(cancel_proc)
        raise asyncio.CancelledError()

    with patch.object(ios_r, "master_up", return_value=True), \
         patch("moabile._pull_tar_stream", side_effect=_pull_cancel), \
         patch("moabile.safe_killpg") as m_killpg, \
         patch("moabile._reap_force") as m_reap:
        try:
            await ios_r.pull("/var/mobile/file.txt", str(TMP))
            raise AssertionError("expected CancelledError")
        except asyncio.CancelledError:
            assert m_killpg.called and m_reap.called

    # server_files pre-existing incomplete unpack dir does NOT delete valid .deb
    sv_ver = "88.88.88"
    sv_unpacked = moabile.CACHE / f"frida-{sv_ver}-iphoneos-arm64"
    sv_deb = moabile.CACHE / f"frida_{sv_ver}_iphoneos-arm64.deb"
    try:
        sv_unpacked.mkdir(parents=True, exist_ok=True)
        sv_deb.write_bytes(b"Z" * moabile.MIN_SERVER_BYTES)
        ios_r.prune_cache = AsyncMock()  # type: ignore[method-assign]
        assert await ios_r.server_files(sv_ver, "arm64") is None
        assert sv_deb.exists() and not sv_unpacked.exists()

        sv_unpacked.mkdir(parents=True, exist_ok=True)
        (sv_unpacked / "var/jb/usr/sbin").mkdir(parents=True, exist_ok=True)
        (sv_unpacked / "var/jb/usr/sbin/frida-server").touch()
        assert await ios_r.server_files(sv_ver, "arm64") is None
        assert sv_deb.exists() and not sv_unpacked.exists()
    finally:
        shutil.rmtree(sv_unpacked, ignore_errors=True)
        sv_deb.unlink(missing_ok=True)

    # clear_app_data removes no suffix-stripped token & escapes ERE metacharacters
    kill_c, clean_p, n_valid = ios_r._clear_app_plan(
        "com.acme.DemoApp", "DemoApp", "/Applications/Demo+App[1].app",
        ["/var/mobile/Containers/Data/Application/OK"],
    )
    assert n_valid == 1
    assert any(r"Demo\+App\[1\]\.app" in c for c in kill_c)
    assert not any("defaults delete com.acme.demo " in p.lower() for p in clean_p)
    assert not any("/var/run" in p for p in clean_p)

    # _read_plist_ids fail-closed on garbage base64
    with patch.object(ios_r, "run", return_value=(0, "@plist /a.plist\n!invalid!\n@endplist\n")):
        assert await ios_r._read_plist_ids(["/a.plist"]) == {"/a.plist": set()}

    # 9. MOABile detached guards, FilesScreen/ScriptScreen/LogPane/StreamPane/TerminalPane UI
    app_reg = moabile.MOABile()
    tok = active_app.set(app_reg)
    try:
        dp_m = StubPanel("mob-reg", app_reg)
        dp_m.package = "com.mob.app"
        seq_att: list[bool] = []
        with patch.object(app_reg, "target", return_value=dp_m), \
             patch.object(app_reg, "_still_attached", side_effect=lambda _p: seq_att.pop(0)), \
             patch.object(dp_m, "start_tool") as m_reg_st, \
             patch.object(dp_m, "install", new=AsyncMock(return_value=(0, "ok"))) as m_reg_inst, \
             patch.object(dp_m, "save_app", new=AsyncMock()) as m_reg_save, \
             patch.object(dp_m, "clear_app_data", new=AsyncMock(return_value=True)) as m_reg_cad:
            with patch.object(app_reg, "push_screen_wait", new=AsyncMock(return_value="")), \
                 patch.object(dp_m, "ensure_frida", new=AsyncMock(return_value=True)), \
                 patch.object(dp_m, "app_pid", new=AsyncMock(return_value="9")), \
                 patch.object(dp_m, "wake_app", new=AsyncMock(return_value=None)):
                seq_att[:] = [True, True, False]
                await moabile.MOABile.action_objection.__wrapped__(app_reg)
                assert not m_reg_st.called

            with patch.object(
                app_reg, "push_screen_wait", new=AsyncMock(side_effect=["/tmp/a.apk", True]),
            ):
                seq_att[:] = [True, False]
                await moabile.MOABile.action_install.__wrapped__(app_reg)
                assert not m_reg_inst.called
            with patch.object(
                app_reg, "push_screen_wait", new=AsyncMock(side_effect=["/tmp/a.apk", True]),
            ):
                seq_att[:] = [True, True, False]
                await moabile.MOABile.action_install.__wrapped__(app_reg)
                m_reg_inst.assert_awaited_once_with("/tmp/a.apk")

            with patch.object(app_reg, "push_screen_wait", new=AsyncMock(return_value=str(TMP))), \
                 patch.object(
                     dp_m, "existing_exports", new=AsyncMock(return_value=[TMP / "x.apk"]),
                 ):
                seq_att[:] = [True, False]
                await moabile.MOABile.action_save_app.__wrapped__(app_reg)
                assert not m_reg_save.called

            with patch.object(app_reg, "push_screen_wait", new=AsyncMock(return_value=True)):
                seq_att[:] = [False]
                await moabile.MOABile.action_clear_app_data.__wrapped__(app_reg)
                assert not m_reg_cad.called
    finally:
        active_app.reset(tok)

    # copy_to_clipboard runs _clipboard_via with expected cmd/text
    app_cb = moabile.MOABile()
    cb_calls: list[tuple[list[str], str]] = []
    with patch("sys.platform", "darwin"), \
         patch.object(app_cb, "_clipboard_via", side_effect=lambda c, t: cb_calls.append((c, t))), \
         patch.object(app_cb, "run_worker", side_effect=lambda fn, **_kw: fn()):
        app_cb.copy_to_clipboard("copied!")
    assert cb_calls == [(["pbcopy"], "copied!")]

    # Mounted UI regression test for TerminalPane/LogPane/StreamPane/FilesScreen/ScriptScreen
    (TMP / "reg_host").mkdir(exist_ok=True)
    (TMP / "reg_host" / "  spaced.txt  ").write_text("hi")
    (TMP / "reg_host" / "dangling").symlink_to("/nonexistent/target")
    app_ui = moabile.MOABile()
    ds = moabile.DepsScreen([
        moabile.Tool("core", "core tool", "", "", present=False),
        moabile.Tool("adb", "android tools", "", "android", present=False),
        moabile.Tool("idevice_id", "ios tools", "", "ios", present=True),
    ])
    assert ds.blocked is True and ds.ready == ["ios"]
    with patch.object(moabile.MOABile, "startup"):
        async with moabile.MOABile().run_test() as ds_pilot:
            await ds_pilot.app.push_screen(ds)
            await ds_pilot.pause()
            txt = " ".join(str(s.render()) for s in ds.query(moabile.Static))
            assert "install core first." in txt and "adb" in txt

    dl_chk = moabile.DeviceList(ios_r)
    with patch.object(ios_r, "run", new=AsyncMock(return_value=(0, ""))) as m_dl_run:
        assert await dl_chk.is_dir("d") is True
        assert await dl_chk.exists("d") is True
        assert any("test -d" in str(c) for c in m_dl_run.call_args_list)
        assert any("test -L" in str(c) for c in m_dl_run.call_args_list)

    with patch.object(moabile.MOABile, "startup"):
        async with app_ui.run_test() as pilot:
            panel = StubPanel("ui-reg", app_ui)
            panel.run = lambda *_a, **_kw: _async_val((0, ""))  # type: ignore[method-assign]
            await app_ui.screen.mount(panel)
            await pilot.pause()
            panel.mirror = MagicMock(poll=lambda: 0)
            await panel.refresh_stats()
            assert panel.mirror is None

            # Mount FilesScreen & test symlink-to-dir chose, delete dir guard, _still_open False
            fs = moabile.FilesScreen(panel)
            await app_ui.push_screen(fs)
            await pilot.pause()
            hl = fs.host
            hl.go(str(TMP / "reg_host"))
            await pilot.pause()
            assert await hl.exists("dangling") is True
            hl.go("~/")
            assert hl.path == str(Path("~/").expanduser())

            with patch.object(fs.device, "is_dir", new=AsyncMock(return_value=True)), \
                 patch.object(fs.device, "go") as m_go:
                await fs._handle_chose.__wrapped__(
                    fs, moabile.FileList.Chose(fs.device, "/var/symlink_dir"),
                )
                m_go.assert_called_once_with("/var/symlink_dir")

            panel.package = "com.mob"
            with patch.object(fs, "_still_open", return_value=False), \
                 patch.object(panel, "data_dir", new=AsyncMock(return_value="/data/x")), \
                 patch.object(fs.device, "go") as m_go_det:
                await fs.action_app_dir.__wrapped__(fs)
                assert not m_go_det.called
            panel.package = ""

            with patch.object(fs, "file_at_cursor", return_value=(fs.device, "/var/symdir")), \
                 patch.object(fs.device, "is_dir", new=AsyncMock(return_value=True)), \
                 patch.object(fs.device, "delete", new=AsyncMock()) as m_del_dir:
                await fs.action_delete.__wrapped__(fs)
                assert not m_del_dir.called

            with patch.object(fs, "file_at_cursor", return_value=(fs.device, "/var/f")), \
                 patch.object(fs.device, "is_dir", new=AsyncMock(return_value=False)), \
                 patch.object(app_ui, "push_screen_wait", new=AsyncMock(return_value=True)), \
                 patch.object(fs, "_still_open", side_effect=[True, False]), \
                 patch.object(fs.device, "delete", new=AsyncMock()) as m_del_det:
                await fs.action_delete.__wrapped__(fs)
                assert not m_del_det.called

            with patch.object(fs.device, "exists", new=AsyncMock(return_value=False)), \
                 patch.object(app_ui, "push_screen_wait", new=AsyncMock(return_value=True)), \
                 patch.object(fs, "_still_open", side_effect=[True, False]), \
                 patch.object(panel, "push", new=AsyncMock()) as m_push_det:
                await fs.transfer.__wrapped__(fs, "push", "/tmp/a")
                assert not m_push_det.called

            with patch.object(fs, "file_at_cursor", return_value=(fs.device, "/var/f")), \
                 patch.object(app_ui, "push_screen_wait", new=AsyncMock(return_value="newname")), \
                 patch.object(fs.device, "is_dir", new=AsyncMock(return_value=False)), \
                 patch.object(fs.device, "exists", new=AsyncMock(return_value=True)) as m_ex_det, \
                 patch.object(fs, "_still_open", side_effect=[True, True, False]), \
                 patch.object(fs.device, "rename", new=AsyncMock()) as m_ren_det1:
                await fs.action_rename.__wrapped__(fs)
                assert m_ex_det.called and not m_ren_det1.called

            with patch.object(fs, "file_at_cursor", return_value=(fs.device, "/var/f")), \
                 patch.object(
                     app_ui, "push_screen_wait", new=AsyncMock(side_effect=["newname", True]),
                 ), \
                 patch.object(fs.device, "is_dir", new=AsyncMock(return_value=False)), \
                 patch.object(fs.device, "exists", new=AsyncMock(return_value=True)), \
                 patch.object(fs, "_still_open", side_effect=[True, True, True, False]), \
                 patch.object(fs.device, "rename", new=AsyncMock()) as m_ren_det2:
                await fs.action_rename.__wrapped__(fs)
                assert not m_ren_det2.called

            app_ui.pop_screen()
            await pilot.pause()

            # ScriptScreen.action_here on invalid dir
            scr = moabile.ScriptScreen(str(TMP), pick_dir=True)
            await app_ui.push_screen(scr)
            await pilot.pause()
            scr.side.path = "/nonexistent_dir_reg_xyz"
            scr.action_here()
            assert len(app_ui.screen_stack) > 1
            app_ui.pop_screen()
            await pilot.pause()

            # LogPane wide-char crop & eviction selection shift/clear
            class _LpApp(moabile.App):
                def compose(self) -> moabile.ComposeResult:
                    yield moabile.LogPane(max_lines=4)

            async with _LpApp().run_test() as lp_pilot:
                lp = lp_pilot.app.query_one(moabile.LogPane)
                lp.write("漢字abc")
                await lp_pilot.pause()
                lp.selection_start = (4, 0)
                lp.selection_end = (7, 0)
                assert lp.get_selected_text() == "abc"
                lp.selection_start = (0, 2)
                lp.selection_end = (2, 3)
                for idx in range(5):
                    lp.write(f"evict {idx}")
                await lp_pilot.pause()
                assert lp.has_selection
                for idx in range(6):
                    lp.write(f"gone {idx}")
                await lp_pilot.pause()
                assert not lp.has_selection

            # StreamPane debounce & eviction when mounted
            sp_m = moabile.StreamPane(panel, "logcat", "logcat")
            sp_m._open = True
            panel._panes.append(sp_m)
            await panel.mount(sp_m)
            await pilot.pause()
            sp_m.append_lines([f"match {i}" for i in range(1500)])
            sp_m.append_lines([f"match {i}" for i in range(1500, 2005)])
            assert len(sp_m._raw) == 2000 and sp_m._shown == 2000
            inp = sp_m.filter_input
            inp.value = "match 19"
            await pilot.pause(0.02)
            assert sp_m._filter_timer is not None
            sp_m._filter_submitted(
                moabile.Input.Submitted(inp, "match 19"),
            )
            assert sp_m._filter_timer is None
            sp_m._history_idx = 0
            sp_m.focus_filter()
            assert sp_m._history_idx == len(sp_m._history or ())
            await sp_m.remove()

            # TerminalPane paused key swallow + live _readable poll()==None -> _eof_timer
            tp_u = moabile.TerminalPane(panel, "tp-u")
            panel._panes.append(tp_u)
            await panel.mount(tp_u)
            await pilot.pause()
            tp_u.exited = 2
            tp_u.on_key(events.Key("a", "a"))
            assert tp_u.exited == 2
            tp_u.exited = None
            tp_u.vt = moabile.pyte.HistoryScreen(20, 4, history=50)
            tp_u.stream = moabile.pyte.ByteStream(tp_u.vt)
            tp_u.proc = type("LiveP", (), {"pid": None, "poll": lambda s: None, "wait": lambda s, **k: 0})()
            tp_u.fd = 123
            tp_u.history_offset = 1
            with patch("os.read", return_value=b"a\nb\nc\nd\ne\nf\n"):
                tp_u._readable()
            assert tp_u.history_offset > 1
            with patch("os.read", return_value=b""), \
                 patch("os.close"), \
                 patch("asyncio.get_running_loop", return_value=MagicMock()):
                tp_u._readable()
            assert tp_u._eof_timer is not None and tp_u.running
            tp_u.proc = type("DoneP", (), {"pid": None, "poll": lambda s: 0, "wait": lambda s, **k: 0})()
            tp_u._teardown(sync=True)
            assert tp_u._eof_timer is None
            await tp_u.remove()

            # Concurrent action_rescan & refresh_devices stale reap after _toggling cleared
            p1 = StubPanel("res-1", app_ui)
            p2 = StubPanel("res-2", app_ui)
            rescan_hits: list[str] = []
            p1.load_packages = lambda: (rescan_hits.append("1"), _async_val(None))[1]  # type: ignore[assignment]
            p2.load_packages = lambda: (rescan_hits.append("2"), _async_val(None))[1]  # type: ignore[assignment]
            p_toggled = StubPanel("gone-tog", app_ui)
            with patch.object(moabile.MOABile, "panels",
                              new_callable=PropertyMock, return_value=[p1, p2]), \
                 patch.object(app_ui, "refresh_devices", new=AsyncMock(return_value=None)):
                app_ui._ticking = False
                await moabile.MOABile.action_rescan.__wrapped__(app_ui)
            assert sorted(rescan_hits) == ["1", "2"]

            app_ui.serials = ["stay"]
            app_ui.waiting = []
            app_ui.kinds = {"stay": "android"}
            with patch.object(
                app_ui, "attached", new=AsyncMock(return_value=({"stay": "android"}, [])),
            ), patch.object(
                moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[p_toggled],
            ), patch.object(
                p_toggled, "shutdown", new=AsyncMock(return_value=None),
            ) as m_sd, patch.object(
                p_toggled, "remove", new=AsyncMock(return_value=None),
            ) as m_rm:
                await app_ui.refresh_devices()
                assert m_sd.called and m_rm.called
            await panel.remove()
    shutil.rmtree(TMP / "reg_host", ignore_errors=True)
    print("PASS targeted audit regressions")


async def test_audit_round2_regressions() -> None:
    """Real behavioral regressions for all round-2 audit findings."""
    from textual._context import active_app

    mini = _MiniApp()

    def _spawn_sleep() -> subprocess.Popen[bytes]:
        return subprocess.Popen(["sleep", "30"], start_new_session=True)

    # 1. Real sh checks: iOS _clear_app_plan precedence, Android shell_argv ENV/PS1,
    #    detect_art_update ls denial, push_as_root file-over-dir / dir-over-broken-symlink
    _kp, plan_parts, n_vc = moabile.IosPanel._clear_app_plan(
        "com.acme.FailWipe", "FailWipe", "/Applications/FailWipe.app",
        ["/var/mobile/Containers/Data/Application/NO_SUCH_CONT_XYZ"],
    )
    assert n_vc == 1
    sh_rc, _, _ = await asyncio.to_thread(_run_sh, " && ".join(plan_parts))
    assert sh_rc != 0, "trailing || true masked failed container wipe"

    ap_sh = moabile.AndroidPanel("emu-sh", cast(moabile.MOABile, mini))
    ap_sh.root = True
    ap_sh.props = {"ro.product.device": "dev"}
    argv_sh, _ = await ap_sh.shell_argv()
    fake_su_dir = TMP / "r2_su"
    fake_su_dir.mkdir(exist_ok=True)
    try:
        (fake_su_dir / "su").write_text(
            "#!/bin/sh\nif [ \"$1\" = \"-p\" ] && [ \"$2\" = \"-c\" ]; then exit 0; fi\n"
            "printf 'ENV=%s|PS1=%s\\n' \"${ENV:-EMPTY}\" \"$PS1\"\n",
        )
        (fake_su_dir / "su").chmod(0o755)
        env_su = {**os.environ, "PATH": f"{fake_su_dir}:/bin:/usr/bin", "ENV": "/etc/profile"}
        su_rc, su_out, _ = await asyncio.to_thread(_run_sh, argv_sh[5], env_su)
        assert su_rc == 0 and su_out == "ENV=EMPTY|PS1=dev:$PWD # \n", (su_rc, su_out)

        # detect_art_update real sh probe when ls exits non-zero
        (fake_su_dir / "pm").write_text(
            "#!/bin/sh\necho 'package:/data/apex/active/com.google.android.art@1.apex'\n",
        )
        (fake_su_dir / "pm").chmod(0o755)
        (fake_su_dir / "ls").write_text("#!/bin/sh\nexit 2\n")
        (fake_su_dir / "ls").chmod(0o755)
        probe_cmd = ""

        async def _capture_probe(*args: str, **_kw: object) -> tuple[int, str]:
            nonlocal probe_cmd
            probe_cmd = args[1]
            rc, out, err = await asyncio.to_thread(_run_sh, probe_cmd, env_su)
            return rc, out + err

        ap_sh.adb = _capture_probe  # type: ignore[assignment]
        assert await ap_sh.detect_art_update() is True
    finally:
        shutil.rmtree(fake_su_dir, ignore_errors=True)

    # Real sh push_as_root file-over-dir refusal and dir-over-broken-symlink
    sh_push_dir = TMP / "r2_push_sh"
    sh_push_dir.mkdir(exist_ok=True)
    try:
        local_f = sh_push_dir / "item.txt"
        local_f.write_text("payload")
        existing_d = sh_push_dir / "dest_dir"
        existing_d.mkdir()
        st_f = sh_push_dir / "staged_item.txt"
        st_f.write_text("payload")
        ap_sh.staging_dir = str(sh_push_dir)

        async def _real_copy_in(local: str, remote: str) -> tuple[int, str]:
            if Path(local).is_file():
                Path(remote).write_text("payload")
            else:
                shutil.copytree(local, remote, dirs_exist_ok=True)
            return 0, "ok"

        async def _real_run_sh(
            cmd: str, timeout: float = 15, root: bool = True,
        ) -> tuple[int, str]:
            rc, _out, err = await asyncio.to_thread(_run_sh, cmd)
            return rc, err

        ap_sh.copy_in = _real_copy_in  # type: ignore[method-assign]
        ap_sh.run = _real_run_sh  # type: ignore[assignment]
        rc_fd, out_fd = await ap_sh.push_as_root(str(local_f), str(existing_d))
        assert rc_fd != 0 and "directory" in out_fd
        assert not (existing_d / st_f.name).exists() and existing_d.is_dir()

        local_d = sh_push_dir / "src_dir"
        local_d.mkdir()
        (local_d / "inner.txt").write_text("new")
        target_sym = sh_push_dir / "dest_sym_dir"
        (target_sym / "src_dir").parent.mkdir(exist_ok=True)
        dest_broken = target_sym / "src_dir"
        dest_broken.symlink_to("/nonexistent_broken_target")
        rc_ds, _ = await ap_sh.push_as_root(str(local_d), str(target_sym), as_dir=True)
        assert rc_ds == 0 and (dest_broken / "inner.txt").read_text() == "new"
    finally:
        shutil.rmtree(sh_push_dir, ignore_errors=True)

    # 2. _read_plist_ids real sh stdin base64 & missing base64 rc==127 warning
    ios_r2 = moabile.IosPanel("ios-r2", cast(moabile.MOABile, mini))
    plist_file = TMP / "r2_test.plist"
    try:
        plist_file.write_bytes(
            plistlib.dumps({"CFBundleIdentifier": "com.real.b64"}, fmt=plistlib.FMT_BINARY),
        )

        async def _sh_plist(script: str, **_kw: object) -> tuple[int, str]:
            rc, out, err = await asyncio.to_thread(_run_sh, script)
            return rc, out + err

        ios_r2.run = _sh_plist  # type: ignore[assignment]
        parsed_ids = await ios_r2._read_plist_ids([str(plist_file)])
        assert parsed_ids == {str(plist_file): {"com.real.b64"}}, parsed_ids

        async def _sh_nob64(script: str, **_kw: object) -> tuple[int, str]:
            rc, out, err = await asyncio.to_thread(
                _run_sh, script, {"PATH": "/nonexistent_empty"},
            )
            return rc, out + err

        ios_r2.run = _sh_nob64  # type: ignore[assignment]
        assert await ios_r2._read_plist_ids([str(plist_file)]) == {str(plist_file): set()}
        assert "base64" in ios_r2._said
    finally:
        plist_file.unlink(missing_ok=True)

    # 3. echo_off on non-TTY pipe fd (termios.error)
    r_p, w_p = os.pipe()
    try:
        assert moabile.echo_off(r_p) is False
    finally:
        os.close(r_p)
        os.close(w_p)

    # 4. _extract_tar_safe: 2-symlink chain, ELOOP, 0o444 overwrite, LNKTYPE, dir/file collisions
    t_chain = TMP / "r2_tar_chain"
    try:
        chain_bytes = _make_tar([
            ("a/b/esc", b"", tarfile.SYMTYPE, "p/../..", 0o777),
            ("a/b/p", b"", tarfile.SYMTYPE, "../..", 0o777),
        ])
        with tarfile.open(fileobj=io.BytesIO(chain_bytes), mode="r:") as tf:
            try:
                moabile._extract_tar_safe(tf, t_chain)
                raise AssertionError("expected ValueError for 2-symlink escape")
            except ValueError as exc:
                assert "unsafe tar symlink" in str(exc)
        assert not (t_chain / "a/b/esc").is_symlink()

        loop_bytes = _make_tar([
            ("c1", b"", tarfile.SYMTYPE, "c2", 0o777),
            ("c2", b"", tarfile.SYMTYPE, "c1", 0o777),
        ])
        with tarfile.open(fileobj=io.BytesIO(loop_bytes), mode="r:") as tf:
            try:
                moabile._extract_tar_safe(tf, t_chain)
                raise AssertionError("expected ValueError for symlink loop")
            except ValueError:
                pass

        t_cyc2 = TMP / "r2_tar_cyc2"
        t_cyc2.mkdir(exist_ok=True)
        (t_cyc2 / "c1").symlink_to("c2")
        (t_cyc2 / "c2").symlink_to("c1")
        cyc_single = _make_tar([("sub_cyc", b"", tarfile.SYMTYPE, "c1", 0o777)])
        with tarfile.open(fileobj=io.BytesIO(cyc_single), mode="r:") as tf:
            moabile._extract_tar_safe(tf, t_cyc2)
        assert not (t_cyc2 / "sub_cyc").is_symlink()
        shutil.rmtree(t_cyc2, ignore_errors=True)

        # Overwrite 0o444 file, forward sym, LNKTYPE hardlink, OSError fallback, sym->file overwrite
        ro_bytes = _make_tar([
            ("sym_fwd", b"", tarfile.SYMTYPE, "ro.txt", 0o777),
            ("ro.txt", b"v1", tarfile.REGTYPE, "", 0o444),
            ("ro.txt", b"v2", tarfile.REGTYPE, "", 0o444),
            ("hl_ok", b"", tarfile.LNKTYPE, "ro.txt", 0o644),
            ("sym_over", b"", tarfile.SYMTYPE, "ro.txt", 0o777),
            ("sym_over", b"nowreg", tarfile.REGTYPE, "", 0o644),
        ])
        t_ro = TMP / "r2_tar_ro"
        with tarfile.open(fileobj=io.BytesIO(ro_bytes), mode="r:") as tf:
            moabile._extract_tar_safe(tf, t_ro)
        assert (t_ro / "sym_fwd").read_bytes() == b"v2"
        assert (t_ro / "ro.txt").read_bytes() == b"v2"
        assert (t_ro / "hl_ok").read_bytes() == b"v2"
        assert (t_ro / "sym_over").read_bytes() == b"nowreg"

        with patch("os.link", side_effect=OSError("EXDEV")):
            hl_fb = _make_tar([
                ("ro.txt", b"v2", tarfile.REGTYPE, "", 0o644),
                ("hl_ok", b"", tarfile.LNKTYPE, "ro.txt", 0o644),
            ])
            with tarfile.open(fileobj=io.BytesIO(hl_fb), mode="r:") as tf:
                moabile._extract_tar_safe(tf, t_ro)
        shutil.rmtree(t_ro, ignore_errors=True)

        # Unsafe hardlink & type collisions
        for bad_entry in (
            [("bad_hl", b"", tarfile.LNKTYPE, "../out", 0o644)],
            [("d", b"", tarfile.DIRTYPE, "", 0o755),
             ("ok", b"x", tarfile.REGTYPE, "", 0o644),
             ("d", b"", tarfile.LNKTYPE, "ok", 0o644)],
            [("f", b"x", tarfile.REGTYPE, "", 0o644),
             ("f", b"", tarfile.DIRTYPE, "", 0o755)],
            [("d", b"", tarfile.DIRTYPE, "", 0o755),
             ("d", b"x", tarfile.REGTYPE, "", 0o644)],
            [("d", b"", tarfile.DIRTYPE, "", 0o755),
             ("ok", b"x", tarfile.REGTYPE, "", 0o644),
             ("d", b"", tarfile.SYMTYPE, "ok", 0o777)],
            [("bad_hl2", b"", tarfile.LNKTYPE, "missing", 0o644)],
        ):
            t_coll = TMP / "r2_tar_coll"
            shutil.rmtree(t_coll, ignore_errors=True)
            with tarfile.open(fileobj=io.BytesIO(_make_tar(bad_entry)), mode="r:") as tf:
                try:
                    moabile._extract_tar_safe(tf, t_coll)
                    raise AssertionError(f"expected ValueError for {bad_entry}")
                except ValueError:
                    pass
            shutil.rmtree(t_coll, ignore_errors=True)
    finally:
        shutil.rmtree(t_chain, ignore_errors=True)

    # _pull_tar_stream combines extract_err and err_msg, and guards late timer callback
    rc_both, err_both = moabile._pull_tar_stream(
        [sys.executable, "-c", "import sys; sys.stderr.write('ssh err'); sys.stdout.write('bad')"],
        b"", TMP, 5, [],
    )
    assert rc_both == 1 and "ssh err" in err_both and err_both != "ssh err"
    rc_ext_only, err_ext_only = moabile._pull_tar_stream(
        [sys.executable, "-c", "import sys; sys.stdout.write('bad')"],
        b"", TMP, 5, [],
    )
    assert rc_ext_only == 1 and err_ext_only

    captured_timers: list[Any] = []
    orig_timer = threading.Timer

    def _cap_timer(interval: float, fn: Any) -> Any:
        t = orig_timer(interval, fn)
        captured_timers.append(fn)
        return t

    empty_tar_py = (
        "import sys, tarfile, io; b = io.BytesIO(); "
        "tarfile.open(fileobj=b, mode='w').close(); sys.stdout.buffer.write(b.getvalue())"
    )
    with patch("threading.Timer", side_effect=_cap_timer):
        rc_t, _ = moabile._pull_tar_stream([sys.executable, "-c", empty_tar_py], b"", TMP, 5, [])
        assert rc_t == 0 and captured_timers
        captured_timers[-1]()  # timer callback fires after proc.wait(): must be no-op

    # _zip_dir_preserving_symlinks keeps empty real dir
    z_empty_src = TMP / "r2_zip_empty"
    z_empty_out = TMP / "r2_zip_empty.zip"
    try:
        (z_empty_src / "empty_sub").mkdir(parents=True)
        moabile._zip_dir_preserving_symlinks(z_empty_src, z_empty_out)
        with zipfile.ZipFile(z_empty_out) as zf:
            assert "empty_sub/" in zf.namelist()
    finally:
        shutil.rmtree(z_empty_src, ignore_errors=True)
        z_empty_out.unlink(missing_ok=True)

    # 5. format_log_lines Unicode case folding & LogPane horizontal scroll selection
    unicode_txt = moabile.format_log_lines(["\u0130abc TARGET"], "target")
    assert any(s.start == 5 and s.end == 11 for s in unicode_txt.spans), unicode_txt.spans

    class _HScrollLpApp(moabile.App):
        def compose(self) -> moabile.ComposeResult:
            yield moabile.LogPane(wrap=False, max_lines=10)

    async with _HScrollLpApp().run_test(size=(15, 6)) as lp_pilot:
        lp = lp_pilot.app.query_one(moabile.LogPane)
        lp.write("0123456789abcdefghij")
        lp.write("0123456789klmnopqrst")
        lp.write("0123456789uvwxyz")
        await lp_pilot.pause()
        lp.scroll_to(x=5, y=0, animate=False)
        await lp_pilot.pause()
        cell = lp._mouse_cell(
            events.MouseDown(lp, 2, 0, 0, 0, 1, False, False, False),
        )
        assert cell[0] == 7, cell
        lp.selection_start = (7, 0)
        lp.selection_end = (12, 0)
        assert lp.get_selected_text() == "789ab"
        lp.render_line(0)
        lp.selection_start = (7, 0)
        lp.selection_end = (12, 2)
        lp.render_line(0)
        lp.render_line(1)
        lp.render_line(2)

    # 6. purge_all_client_venvs skips locked venv; duplicate objection candidate skipped + else hit
    v_locked = moabile.client_venv_dir("81.0.0")
    v_unlocked = moabile.client_venv_dir("81.0.1")
    v_dup = moabile.client_venv_dir("81.0.2")
    try:
        v_locked.mkdir(parents=True, exist_ok=True)
        v_unlocked.mkdir(parents=True, exist_ok=True)
        lock81 = moabile._CLIENT_LOCKS.setdefault("81.0.0", asyncio.Lock())
        async with lock81:
            removed = await moabile.purge_all_client_venvs()
            assert removed >= 1 and v_locked.exists() and not v_unlocked.exists()

        # Exact failing ["frida==81.0.2", "frida-tools", "objection"] is skipped once failed,
        # and third candidate ["frida>=81.0.2,<81.1.0", "frida-tools"] tries objection once
        seen_cmds: list[tuple[str, ...]] = []
        f81 = moabile.client_frida_bin("81.0.2")

        async def _fake_dup_sh(*cmd: str, **_kw: object) -> tuple[int, str]:
            if "pip" in cmd[0]:
                seen_cmds.append(tuple(cmd[2:]))
                if cmd[2] == "frida>=81.0.2,<81.1.0" and "objection" not in cmd:
                    f81.parent.mkdir(parents=True, exist_ok=True)
                    f81.touch()
                    return 0, "ok"
                return 1, "obj conflict"
            return 0, "ok"

        dup_logs: list[str] = []
        with patch("shutil.which", return_value=None), patch("moabile.sh", side_effect=_fake_dup_sh):
            assert await moabile.ensure_client_venv("81.0.2", dup_logs.append) == f81
        assert seen_cmds.count(("frida==81.0.2", "frida-tools", "objection")) == 1, seen_cmds
        assert any("objection install skipped" in m for m in dup_logs)
    finally:
        shutil.rmtree(v_locked, ignore_errors=True)
        shutil.rmtree(v_unlocked, ignore_errors=True)
        shutil.rmtree(v_dup, ignore_errors=True)
        moabile._CLIENT_LOCKS.pop("81.0.0", None)

    # 7. ensure_frida cache protection (_ACTIVE_FRIDA_VERSIONS), lock, failure reset, download OSError
    p_a = StubPanel("pa", cast(moabile.MOABile, mini))
    p_b = StubPanel("pb", cast(moabile.MOABile, mini))
    mini.panels = [p_a, p_b]
    p_a.frida_platform = p_b.frida_platform = "android"
    p_a.server_arch = p_b.server_arch = lambda: "arm64"  # type: ignore[assignment]
    p_a.frida_blocker = p_b.frida_blocker = lambda: _async_val(None)  # type: ignore[assignment]
    p_a.frida_pid = p_b.frida_pid = lambda: _async_val(None)  # type: ignore[assignment]
    p_a.server_bytes = p_b.server_bytes = lambda: _async_val(None)  # type: ignore[assignment]
    p_a.check_art_module = p_b.check_art_module = lambda: _async_val(True)  # type: ignore[assignment]

    async def _local_ver_16() -> tuple[str | None, str]:
        return "16.5.9", ""

    async def _push_ok(_l: str, _r: str, *, as_dir: bool = False) -> tuple[int, str]:
        return 0, "ok"

    p_a._local_frida_version = _local_ver_16  # type: ignore[method-assign]
    p_b._local_frida_version = _local_ver_16  # type: ignore[method-assign]

    srv_custom = moabile.CACHE / "frida-server-71.1.1-android-arm64"
    srv_other = moabile.CACHE / "frida-server-72.2.2-android-arm64"
    try:
        moabile.CACHE.mkdir(parents=True, exist_ok=True)
        srv_custom.write_bytes(b"C" * moabile.MIN_SERVER_BYTES)
        srv_other.write_bytes(b"O" * moabile.MIN_SERVER_BYTES)
        entered_a = asyncio.Event()
        release_a = asyncio.Event()

        async def _slow_files_a(_ver: str, _arch: str) -> list[tuple[Path, str]]:
            entered_a.set()
            await release_a.wait()
            return [(srv_custom, "/data/local/tmp/frida-server")]

        p_a.mob.push_screen_wait = lambda s: (  # type: ignore[assignment]
            _async_val("c") if isinstance(s, moabile.ConfirmScreen) else _async_val("71.1.1")
        )
        p_a.server_files = _slow_files_a  # type: ignore[assignment]
        p_a.push = _push_ok  # type: ignore[assignment]
        p_a.run = lambda _c, **_kw: _async_val((0, ""))  # type: ignore[assignment]
        p_a.launch_server = lambda _w: _async_val(False)  # type: ignore[assignment]

        task_a = asyncio.create_task(p_a.ensure_frida())
        await entered_a.wait()
        # Concurrent count=2 check and Panel B prune preservation
        moabile._ACTIVE_FRIDA_VERSIONS["71.1.1"] += 1
        assert await p_b._fetch_arch_file(
            "72.2.2", ["arm64"],
            lambda a: f"frida-server-72.2.2-android-{a}",
            lambda a: f"https://example/{a}",
        ) == ("arm64", srv_other)
        assert srv_custom.exists(), "Panel B pruned Panel A's in-flight version"
        # purge_frida with active version preserves srv_custom
        p_b.do_purge = lambda **_kw: _async_val(True)  # type: ignore[assignment]
        p_b.mob.push_screen_wait = lambda _s: _async_val("a")  # type: ignore[assignment]
        await p_b.purge_frida()
        assert srv_custom.exists()
        release_a.set()
        assert await task_a is False
        moabile._ACTIVE_FRIDA_VERSIONS.pop("71.1.1", None)
        assert p_a.frida_version is None, "failed launch left stale frida_version"
        # toggle_frida when server is down goes through _frida_lock -> _ensure_frida_locked
        p_b.frida_blocker = lambda: _async_val("blocked")  # type: ignore[assignment]
        await p_b.toggle_frida()
    finally:
        moabile._ACTIVE_FRIDA_VERSIONS.pop("71.1.1", None)
        srv_custom.unlink(missing_ok=True)
        srv_other.unlink(missing_ok=True)
        mini.panels = []

    # download OSError on mkdir and server_bytes rc != 0
    dp_err = StubPanel("dl-err", cast(moabile.MOABile, mini))
    with patch.object(Path, "mkdir", side_effect=OSError("read-only")):
        assert await dp_err.download("https://x", TMP / "no_dl/file") is False
    dp_err.run = lambda _c, **_kw: _async_val((1, "12345"))  # type: ignore[assignment]
    assert await dp_err.server_bytes() is None

    # Android check_art_module rc == 0 without 'success' does not reboot
    ap_art = moabile.AndroidPanel("art-r2", cast(moabile.MOABile, mini))
    art_cmds: list[tuple[object, ...]] = []

    async def _art_perm(*args: object, **_kw: object) -> tuple[int, str]:
        art_cmds.append(args)
        if "uninstall" in str(args):
            return 0, "SecurityException: Permission denial"
        return 0, "package:/data/apex/active/com.google.android.art@1.apex"

    ap_art.adb = _art_perm  # type: ignore[assignment]
    ap_art.root = True
    mini.push_screen_wait = lambda *_a, **_kw: _async_val(True)  # type: ignore[method-assign]
    assert await ap_art.check_art_module() is False
    assert not any("reboot" in str(c) for c in art_cmds)

    # 8. IosPanel concurrency & escaping: master_up, open_master, set_login, load_packages,
    #    server_bytes, _unpack_binaries, server_files OSError, data_dir, escaped paths
    ios_c = moabile.IosPanel("ios-conc", cast(moabile.MOABile, mini))
    ios_c.password = "old"
    ios_c.master_said = False

    # set_login rejects Unicode digits without raising
    with patch.object(mini, "push_screen_wait", new=AsyncMock(return_value="mobile@127.0.0.1:\u00b2\u00b2")):
        await ios_c.set_login()

    # master_up detects gen bump after tunnel_up, open_master, and second open_master
    ios_c._conn_gen = 0

    async def _tunnel_bumps_gen() -> bool:
        ios_c._conn_gen += 1
        return True

    async def _om_bumps_gen(_pw: str) -> str:
        ios_c._conn_gen += 1
        return "ssh cancelled"

    with patch.object(ios_c, "tunnel_up", side_effect=_tunnel_bumps_gen):
        assert await ios_c.master_up() is False

    ios_c._conn_gen = 0
    with patch.object(ios_c, "tunnel_up", new=AsyncMock(return_value=True)), \
         patch.object(ios_c, "open_master", side_effect=_om_bumps_gen):
        assert await ios_c.master_up() is False

    ios_c._conn_gen = 0
    step_om = 0

    async def _om_bump_second(_pw: str) -> str:
        nonlocal step_om
        step_om += 1
        if step_om == 1:
            return "Permission denied"
        ios_c._conn_gen += 1
        return "ssh cancelled"

    with patch.object(ios_c, "tunnel_up", new=AsyncMock(return_value=True)), \
         patch.object(ios_c, "open_master", side_effect=_om_bump_second), \
         patch.object(mini, "push_screen_wait", new=AsyncMock(return_value="typed")):
        assert await ios_c.master_up() is False
        assert ios_c.master_said is False

    # open_master fast keyboard-interactive reprompt & gen bump inside tick loop
    p_kp, s_kp = moabile.pty.openpty()
    fake_p_kp = type("PKp", (), {
        "pid": None, "poll": lambda s: None, "wait": lambda s, timeout=None: 0,
    })()
    os.write(s_kp, b"Password for mobile@iphone: ")

    async def _feed_reprompt() -> None:
        await asyncio.sleep(0.15)
        os.write(s_kp, b"Permission denied.\nPassword for mobile@iphone: ")

    orig_mt = moabile.SSH_MASTER_TICKS
    moabile.SSH_MASTER_TICKS = 20
    try:
        with patch("moabile.spawn_on_pty", return_value=(fake_p_kp, p_kp)), \
             patch("moabile.echo_off", side_effect=[True] + [False] * 30), \
             patch("moabile._reap_force"):
            feeder = asyncio.create_task(_feed_reprompt())
            res_reprompt = await ios_c.open_master("badpw")
            await feeder
        assert "Password for mobile@iphone" in res_reprompt, res_reprompt
    finally:
        moabile.SSH_MASTER_TICKS = orig_mt
        with contextlib.suppress(OSError):
            os.close(s_kp)

    p_g, s_g = moabile.pty.openpty()
    os.close(s_g)
    ios_c._conn_gen = 10

    async def _bump_on_sleep(_sec: float) -> None:
        ios_c._conn_gen += 1

    with patch("moabile.spawn_on_pty", return_value=(fake_p_kp, p_g)), \
         patch("moabile._reap_force"), \
         patch("asyncio.sleep", side_effect=_bump_on_sleep):
        assert await ios_c.open_master("pw") == "ssh cancelled"

    # open_master timeout path returning "ssh did not answer"
    p_to, s_to = moabile.pty.openpty()
    os.close(s_to)
    ios_c._conn_gen = 11
    moabile.SSH_MASTER_TICKS = 2
    try:
        with patch("moabile.spawn_on_pty", return_value=(fake_p_kp, p_to)), \
             patch("moabile.echo_off", return_value=False), \
             patch("moabile._reap_force"):
            assert await ios_c.open_master("pw") == "ssh did not answer"
    finally:
        moabile.SSH_MASTER_TICKS = orig_mt

    # load_packages UUID sync & package_chosen clearing proc_name before bundle_dir
    ios_c.package = "com.app.one"
    ios_c.proc_name = "OldBin"
    ios_c._proc_for = "com.app.one"
    with patch("moabile.installer_takes_commands", new=AsyncMock(return_value=True)), \
         patch("moabile.sh", new=AsyncMock(return_value=(
             0, "com.app.one, One, NewBin, /var/containers/Bundle/UUID-2/New.app\n"
         ))):
        await ios_c.load_packages()
    assert ios_c.proc_bundle == "/var/containers/Bundle/UUID-2/New.app"
    assert ios_c.proc_name == "NewBin" and ios_c._proc_for == "com.app.one"

    with patch("moabile.installer_takes_commands", new=AsyncMock(return_value=True)), \
         patch("moabile.sh", new=AsyncMock(return_value=(
             0, "com.app.one, One, , /var/containers/Bundle/UUID-3/Derived.app\n"
         ))):
        await ios_c.load_packages()
    assert ios_c.proc_name == "Derived" and ios_c._proc_for == "com.app.one"

    with patch("moabile.installer_takes_commands", new=AsyncMock(return_value=False)), \
         patch("moabile.sh", new=AsyncMock(return_value=(0, "com.app.one, 1.0, One\n"))):
        await ios_c.load_packages()
    assert ios_c.proc_bundle == "" and ios_c._proc_for is None

    seen_during_bundle_dir = None

    async def _check_cleared_bundle_dir(**_kw: object) -> str:
        nonlocal seen_during_bundle_dir
        seen_during_bundle_dir = (ios_c.proc_name, ios_c._proc_for)
        return "/Applications/One.app"

    ios_c.proc_name = "StaleName"
    ios_c.bundles = {}
    ios_c.executables = {}
    with patch.object(ios_c, "bundle_dir", side_effect=_check_cleared_bundle_dir):
        await ios_c.package_chosen()
    assert seen_during_bundle_dir == ("", None)
    assert ios_c.proc_name == "One" and ios_c._proc_for == "com.app.one"

    # server_bytes clears _detected_server_path when agent missing
    ios_c.jb = "/var/jb"
    ios_c._detected_server_path = "/stale/path"
    with patch.object(moabile.DevicePanel, "server_bytes", new=AsyncMock(return_value=None)):
        ios_c.run = lambda c, **_kw: _async_val(  # type: ignore[assignment]
            (0, "123456") if "wc -c" in c else (1, ""),
        )
        assert await ios_c.server_bytes() is None
        assert ios_c._detected_server_path is None

    # _unpack_binaries skips directories and server_files handles mkdtemp/replace OSError
    bad_dirs = TMP / "r2_unpack_dirs"
    try:
        (bad_dirs / "frida-server").mkdir(parents=True)
        (bad_dirs / "frida-agent.dylib").mkdir(parents=True)
        (bad_dirs / "real").mkdir(parents=True)
        (bad_dirs / "real/frida-server").write_bytes(b"s")
        (bad_dirs / "real/frida-agent.dylib").write_bytes(b"a")
        s_bin, a_bin = ios_c._unpack_binaries(bad_dirs)
        assert s_bin == bad_dirs / "real/frida-server"
        assert a_bin == bad_dirs / "real/frida-agent.dylib"
    finally:
        shutil.rmtree(bad_dirs, ignore_errors=True)

    ios_c.prune_cache = AsyncMock()  # type: ignore[method-assign]
    deb_mk = moabile.CACHE / "frida_66.0.0_iphoneos-arm64.deb"
    unp_mk = moabile.CACHE / "frida-66.0.0-iphoneos-arm64"
    try:
        shutil.rmtree(unp_mk, ignore_errors=True)
        deb_mk.write_bytes(b"D" * moabile.MIN_SERVER_BYTES)
        with patch("tempfile.mkdtemp", side_effect=OSError("no tmp")):
            assert await ios_c.server_files("66.0.0", "arm64") is None
        tmp_rep = TMP / "r2_rep_tmp"
        tmp_rep.mkdir(exist_ok=True)
        with patch("tempfile.mkdtemp", return_value=str(tmp_rep)), \
             patch("moabile.unpack_deb", return_value=["a", "b"]), \
             patch.object(
                 ios_c, "_unpack_binaries",
                 return_value=(tmp_rep / "s", tmp_rep / "a"),
             ), patch.object(Path, "replace", side_effect=OSError("EXDEV")):
            assert await ios_c.server_files("66.0.0", "arm64") is None
    finally:
        deb_mk.unlink(missing_ok=True)
        shutil.rmtree(unp_mk, ignore_errors=True)

    # data_dir fallback uses -maxdepth 2 & escaped markup paths in install/save_app
    data_cmds: list[str] = []

    async def _rec_data_run(cmd: str, **_kw: object) -> tuple[int, str]:
        data_cmds.append(cmd)
        return 0, ""

    ios_c.run = _rec_data_run  # type: ignore[assignment]
    ios_c.data_containers.clear()
    await ios_c.data_dir(pkg="com.app.one")
    assert any("find /var/mobile/Containers/Data/Application -maxdepth 2" in c for c in data_cmds)

    bracket_dir = TMP / "r2_[bold]"
    bracket_dir.mkdir(exist_ok=True)
    try:
        with patch("moabile.installer_takes_commands", new=AsyncMock(return_value=True)), \
             patch("moabile.sh", new=AsyncMock(return_value=(0, "Complete"))):
            rc_bi, _ = await ios_c.install(str(bracket_dir / "a[/]b.ipa"))
            assert rc_bi == 0
        ios_c.bundles["com.app.one"] = "/var/containers/App.app"
        ios_c.pull = lambda _r, _l: _async_val((0, "ok"))  # type: ignore[assignment]
        with patch(
            "moabile._zip_dir_preserving_symlinks", side_effect=lambda _s, z: z.write_bytes(b"zip"),
        ):
            await ios_c.save_app(str(bracket_dir), pkg="com.app.one")
    finally:
        shutil.rmtree(bracket_dir, ignore_errors=True)

    # 9. MOABile action_log & action_frida_client package change abort, TerminalPane.on_key refresh,
    #    FileList FILE_ROWS cap, FilesScreen._handle_chose, StreamPane pending filter append, shutdown
    app_r2 = moabile.MOABile()
    tok_r2 = active_app.set(app_r2)
    try:
        dp_r2 = StubPanel("mob-r2", app_r2)
        dp_r2.package = "com.first"

        async def _pid_swaps_pkg() -> str | None:
            dp_r2.package = "com.second"
            return "99"

        async def _pid_99() -> str | None:
            return "99"

        async def _log_cmd_swaps(_p: str) -> list[str]:
            dp_r2.package = "com.second"
            return ["adb", "logcat"]

        dp_r2.app_pid = _pid_swaps_pkg  # type: ignore[method-assign]
        with patch.object(app_r2, "target", return_value=dp_r2):
            await moabile.MOABile.action_log.__wrapped__(app_r2)
            dp_r2.package = "com.first"
            await moabile.MOABile.action_frida_client.__wrapped__(app_r2)

        # action_log aborts after log_command if package changed mid-await
        dp_r2.package = "com.first"
        dp_r2.app_pid = _pid_99  # type: ignore[method-assign]
        dp_r2.log_command = _log_cmd_swaps  # type: ignore[method-assign]
        started_streams: list[str] = []
        dp_r2.start_stream = lambda n, *a, **kw: started_streams.append(n)  # type: ignore[assignment]
        with patch.object(app_r2, "target", return_value=dp_r2), \
             patch.object(app_r2, "push_screen_wait", new=AsyncMock(return_value=False)):
            await moabile.MOABile.action_log.__wrapped__(app_r2)
        assert not started_streams

        # action_frida_purge with no active panel preserves active cache versions
        v_p = moabile.client_venv_dir("79.1.6")
        srv_p = moabile.CACHE / "frida-server-79.1.6-android-arm64"
        try:
            v_p.mkdir(parents=True, exist_ok=True)
            srv_p.write_bytes(b"P")
            moabile._ACTIVE_FRIDA_VERSIONS["79.1.6"] = 1
            with patch.object(
                moabile.MOABile, "active", new_callable=PropertyMock, return_value=None,
            ), patch.object(app_r2, "push_screen_wait", new=AsyncMock(return_value=True)):
                await moabile.MOABile.action_frida_purge.__wrapped__(app_r2)
            assert srv_p.exists()
        finally:
            moabile._ACTIVE_FRIDA_VERSIONS.pop("79.1.6", None)
            srv_p.unlink(missing_ok=True)
            shutil.rmtree(v_p, ignore_errors=True)

        # TerminalPane.on_key refresh when snapping history_offset > 0
        tp_k = moabile.TerminalPane(dp_r2)
        tp_k.proc = type("LiveTp", (), {"poll": lambda s: None})()
        tp_k.fd = 123
        tp_k.history_offset = 3
        refreshed = False

        def _mark_refresh(*_a: object, **_kw: object) -> None:
            nonlocal refreshed
            refreshed = True

        tp_k.refresh = _mark_refresh  # type: ignore[method-assign]
        with patch.object(tp_k, "_write_pty"):
            tp_k.on_key(events.Key("a", "a"))
        assert tp_k.history_offset == 0 and refreshed

        # Mounted UI checks: FileList cap, FilesScreen._handle_chose, StreamPane pending filter,
        # shutdown closing guard vs starting stream and concurrent proc/mirror reap
        with patch.object(moabile.MOABile, "startup"):
            async with app_r2.run_test() as p2:
                p_sd = StubPanel("sd-r2", app_r2)
                p_sd.run = lambda *_a, **_kw: _async_val((0, ""))  # type: ignore[assignment]
                await app_r2.screen.mount(p_sd)
                await p2.pause()

                # FileList.reload cap at FILE_ROWS
                fs2 = moabile.FilesScreen(p_sd)
                await app_r2.push_screen(fs2)
                await p2.pause()
                many = "\n".join(f"f{i:04d}" for i in range(moabile.FILE_ROWS + 5))
                with patch.object(fs2.host, "listing", new=AsyncMock(return_value=(0, many))):
                    fs2.host.reload()
                    assert await settle(
                        p2,
                        lambda: len(fs2.host.query_one(moabile.ListView)._nodes)
                        == moabile.FILE_ROWS + 1,
                    )
                nodes = fs2.host.query_one(moabile.ListView)._nodes
                tail_lbl = cast(moabile.ValueItem, nodes[-1]).query_one(moabile.Label).render()
                assert "5 more not shown" in str(tail_lbl)

                # FilesScreen _handle_chose uses full event.path even if device.path mutates
                seen_dir_arg = ""

                async def _fake_is_dir(name: str) -> bool:
                    nonlocal seen_dir_arg
                    seen_dir_arg = name
                    fs2.device.path = "/changed/later"
                    return True

                with patch.object(fs2.device, "is_dir", side_effect=_fake_is_dir), \
                     patch.object(fs2.device, "go") as m_go2:
                    fs2.chose(moabile.FileList.Chose(fs2.device, "/orig/folder"))
                    assert await settle(p2, lambda: m_go2.called)
                    assert seen_dir_arg == "folder"
                    m_go2.assert_called_once_with("/orig/folder")
                app_r2.pop_screen()
                await p2.pause()

                # StreamPane.append_lines with active _filter_timer buffers into _raw cleanly
                sp2 = moabile.StreamPane(p_sd, "logcat", "logcat")
                sp2._open = True
                p_sd._panes.append(sp2)
                await p_sd.mount(sp2)
                await p2.pause()
                sp2.append_lines([f"old {i}" for i in range(210)])
                inp2 = sp2.filter_input
                inp2.value = "new"
                await p2.pause(0.01)
                assert sp2._filter_timer is not None
                before_lines = len(sp2.log_view.lines)
                sp2.append_lines(["new hit line"])
                assert len(sp2.log_view.lines) == before_lines
                assert sp2._raw[-1] == "new hit line"
                sp2._stop_filter_timer()
                await sp2.remove()

                # _stream drains output even while refresh_stats() is blocked, then shuts down cleanly
                gate = asyncio.Event()
                p_sd.refresh_stats = lambda: gate.wait()  # type: ignore[assignment]
                p_sd.start_stream(
                    "logcat", sys.executable, "-c",
                    "import time; print('early line', flush=True); time.sleep(30)",
                )
                assert await settle(
                    p2,
                    lambda: "logcat" in p_sd.stream_panes
                    and "early line" in "\n".join(p_sd.stream_panes["logcat"]._raw),
                )
                gate.set()
                p_sd.stop_stream("logcat")
                await p2.pause()

                # Starting a stream stops an old open StreamPane left after process end
                stale_sp = moabile.StreamPane(p_sd, "logcat", "logcat")
                stale_sp._open = True
                p_sd.stream_panes["logcat"] = stale_sp
                p_sd.start_stream("logcat", "true")
                assert not stale_sp.running
                await settle(p2, lambda: "logcat" not in p_sd.streams)
                p_sd.stop_stream("logcat")
                await p2.pause()

                # shutdown reaps TerminalPane proc and mirror and blocks late start_stream / _stream
                live_term = moabile.TerminalPane(p_sd)
                live_term.proc = await asyncio.to_thread(_spawn_sleep)
                live_term.vt = moabile.pyte.HistoryScreen(20, 5, history=10)
                p_sd._panes.append(live_term)
                p_sd.mirror = await asyncio.to_thread(_spawn_sleep)
                p_sd.start_tool = lambda *_a: None  # type: ignore[method-assign]

                gate2 = asyncio.Event()
                created_p = await asyncio.to_thread(_spawn_sleep)

                async def _slow_subproc(*_a: object, **_kw: object) -> Any:
                    await gate2.wait()
                    return type("AP", (), {
                        "pid": created_p.pid,
                        "stdout": None,
                        "wait": lambda s: asyncio.to_thread(created_p.wait),
                    })()

                try:
                    with patch("asyncio.create_subprocess_exec", side_effect=_slow_subproc):
                        p_sd.start_stream("logcat", "echo", "x")
                        await p2.pause()
                        await p_sd.shutdown()
                        assert p_sd._shutting_down is True
                        p_sd.start_stream("other", "echo", "y")  # no-op when _shutting_down
                        gate2.set()
                        await p2.pause()
                    assert live_term.proc is None and p_sd.mirror is None
                    await asyncio.to_thread(created_p.wait, 2)
                finally:
                    if created_p.poll() is None:
                        created_p.kill()
                        await asyncio.to_thread(created_p.wait, 2)
    finally:
        active_app.reset(tok_r2)

    # 10. publish.yml workflow pinned SHAs, isolated venv python -I, and Python 3.10 + Textual 6.11.0 leg
    wf = (STARTED_IN / ".github/workflows/publish.yml").read_text()
    assert not re.search(r"uses:\s+\S+@(?:v\d+|release/v\d+)\s*$", wf, re.MULTILINE), wf
    assert "python3 -m venv /tmp/moabile-smoke" in wf
    assert "/tmp/moabile-smoke/bin/python -I -c" in wf
    assert "textual==6.11.0" in wf and 'pyte==0.8.0' in wf

    print("PASS round-2 audit regressions")


async def test_audit_round3_regressions() -> None:
    """Behavioral regression checks for all round-3 audit fixes."""
    from textual._context import active_app

    mini3 = _MiniApp()

    # 1. iOS clear_app_data sibling preservation (all_data_dirs + real sh _clear_app_plan + sandboxed guard)
    ios3 = moabile.IosPanel("ios-r3", cast(moabile.MOABile, mini3))
    ios3.package = "com.bank.mobile"
    ios3.proc_name = "Mobile"
    r3_wipe = TMP / "r3_ios_wipe"
    r3_wipe.mkdir(exist_ok=True)
    try:
        prod_cont = r3_wipe / "CONT_PROD"
        sib_cont = r3_wipe / "CONT_UAT"
        for cd in (prod_cont, sib_cont):
            (cd / "Documents").mkdir(parents=True)
            (cd / "Documents" / "secret.db").write_text("db")
            (cd / ".com.apple.mobile_container_manager.metadata.plist").write_text("meta")
        lib_prefs = r3_wipe / "Preferences"
        (lib_prefs / "ByHost").mkdir(parents=True)
        (lib_prefs / "com.bank.mobile.plist").write_text("prod-pref")
        (lib_prefs / "com.bank.mobile.uat.plist").write_text("uat-pref")
        (lib_prefs / "ByHost" / "com.bank.mobile.ABCD1234EF56.plist").write_text("prod-bh")
        (lib_prefs / "ByHost" / "com.bank.mobile.uat.ABCD1234EF56.plist").write_text("uat-bh")
        _, wipe_parts, _ = ios3._clear_app_plan("com.bank.mobile", "Mobile", "", [])
        byhost_pats = [
            p for pat in wipe_parts for p in pat.split()
            if "ByHost/" in p
        ]
        assert byhost_pats and all("[0-9A-Fa-f]" in p for p in byhost_pats), byhost_pats
        remapped = (
            f"rm -rf -- {shlex.quote(str(lib_prefs / 'com.bank.mobile.plist'))} "
            f"{shlex.quote(str(lib_prefs / 'com.bank.mobile.plist'))}.* "
            f"{shlex.quote(str(lib_prefs / 'ByHost/com.bank.mobile'))}."
            + "[0-9A-Fa-f]" * 8
            + "*.plist"
        )
        rc_w, _, _ = await asyncio.to_thread(_run_sh, remapped)
        assert rc_w == 0
        assert not (lib_prefs / "com.bank.mobile.plist").exists()
        assert not (lib_prefs / "ByHost" / "com.bank.mobile.ABCD1234EF56.plist").exists()
        assert (lib_prefs / "com.bank.mobile.uat.plist").read_text() == "uat-pref"
        assert (lib_prefs / "ByHost" / "com.bank.mobile.uat.ABCD1234EF56.plist").read_text() == "uat-bh"

        # Sandboxed bundle without data_dirs fails loudly instead of reporting false success
        ios3.app_pid = lambda: _async_val(None)  # type: ignore[method-assign]
        ios3.bundle_dir = lambda **_kw: _async_val("/var/containers/Bundle/Application/B1/Bank.app")  # type: ignore[assignment]
        ios3.all_data_dirs = lambda **_kw: _async_val([])  # type: ignore[assignment]
        ios3.app_group_dirs = lambda **_kw: _async_val([])  # type: ignore[assignment]
        assert await ios3.clear_app_data() is False

        # Restore real all_data_dirs & test real /bin/sh missing grep warning + _read_plist_ids [missing, valid]
        ios3.all_data_dirs = moabile.IosPanel.all_data_dirs.__get__(ios3, moabile.IosPanel)  # type: ignore[method-assign]
        ios3._said.discard("grep")
        no_grep_bin = r3_wipe / "no_grep_bin"
        no_grep_bin.mkdir()
        if real_find := shutil.which("find"):
            (no_grep_bin / "find").symlink_to(real_find)

        async def _sh_nogrep(script: str, **_kw: object) -> tuple[int, str]:
            rc, out, err = await asyncio.to_thread(
                _run_sh, script, {"PATH": str(no_grep_bin)},
            )
            return rc, out + err

        ios3.run = _sh_nogrep  # type: ignore[assignment]
        assert await ios3.all_data_dirs() == []
        assert "grep" in ios3._said

        good_pl = r3_wipe / "good.plist"
        good_pl.write_bytes(plistlib.dumps({"MCMMetadataIdentifier": "com.bank.mobile"}, fmt=plistlib.FMT_BINARY))

        async def _sh_plist3(script: str, **_kw: object) -> tuple[int, str]:
            rc, out, err = await asyncio.to_thread(_run_sh, script)
            return rc, out + err

        ios3._said.discard("base64")
        ios3.run = _sh_plist3  # type: ignore[assignment]
        ids3 = await ios3._read_plist_ids([str(r3_wipe / "vanished.plist"), str(good_pl)])
        assert ids3[str(good_pl)] == {"com.bank.mobile"}
        assert ids3[str(r3_wipe / "vanished.plist")] == set()
        assert "base64" not in ios3._said
    finally:
        shutil.rmtree(r3_wipe, ignore_errors=True)

    # 2. _extract_tar_safe early-error symlink cleanup, pre-existing host hardlink block, self-hardlink
    t3 = TMP / "r3_tar"
    try:
        t3.mkdir()
        (t3 / ".env").write_text("SECRET=123")
        # Early error after chained symlinks still unlinks escaping symlink in finally
        err_chain = _make_tar([
            ("a/b", b"", tarfile.DIRTYPE, "", 0o755),
            ("escape", b"", tarfile.SYMTYPE, "a/b/c/../../../etc/passwd", 0o777),
            ("a/b/c", b"", tarfile.SYMTYPE, "../..", 0o777),
            ("../abort", b"x", tarfile.REGTYPE, "", 0o644),
        ])
        with tarfile.open(fileobj=io.BytesIO(err_chain), mode="r:") as tf:
            try:
                moabile._extract_tar_safe(tf, t3)
                raise AssertionError("expected ValueError on early tar error")
            except ValueError:
                pass
        assert not (t3 / "escape").is_symlink()

        # Hardlink to pre-existing host file in dest (not extracted from tar) is rejected
        hl_host = _make_tar([("steal.txt", b"", tarfile.LNKTYPE, ".env", 0o644)])
        with tarfile.open(fileobj=io.BytesIO(hl_host), mode="r:") as tf:
            try:
                moabile._extract_tar_safe(tf, t3)
                raise AssertionError("expected ValueError for pre-existing host file hardlink")
            except ValueError as exc:
                assert "unsafe tar hardlink" in str(exc)

        # Self-hardlink a -> a preserves existing extracted file; sym overwrite removes from extracted_files
        self_hl = _make_tar([
            ("self.txt", b"keep", tarfile.REGTYPE, "", 0o644),
            ("self.txt", b"", tarfile.LNKTYPE, "self.txt", 0o644),
            ("gone.txt", b"bye", tarfile.REGTYPE, "", 0o644),
            ("gone.txt", b"", tarfile.SYMTYPE, "self.txt", 0o777),
        ])
        with tarfile.open(fileobj=io.BytesIO(self_hl), mode="r:") as tf:
            moabile._extract_tar_safe(tf, t3)
        assert (t3 / "self.txt").read_bytes() == b"keep"
        assert (t3 / "gone.txt").is_symlink()

        # _pull_tar_stream stdout EOF followed by hung child hits proc.wait TimeoutExpired branch
        hang_py = (
            "import io, sys, tarfile, time; b = io.BytesIO(); "
            "tarfile.open(fileobj=b, mode='w').close(); "
            "sys.stdout.buffer.write(b.getvalue()); sys.stdout.flush(); sys.stdout.close(); "
            "time.sleep(2)"
        )
        rc_to, msg_to = moabile._pull_tar_stream([sys.executable, "-c", hang_py], b"", t3, 0.25, [])
        assert rc_to == 1 and "timed out" in msg_to, (rc_to, msg_to)
    finally:
        shutil.rmtree(t3, ignore_errors=True)

    # 3. unpack_deb catches truncated gzip EOFError & corrupted xz LZMAError cleanly
    rng3 = random.Random(42)
    raw_t = _make_tar([
        ("var/jb/usr/sbin/frida-server", rng3.randbytes(200_000), tarfile.REGTYPE, "", 0o755),
    ])
    deb_bad = TMP / "r3_corrupt.deb"
    xz_bad = bytearray(lzma.compress(raw_t))
    xz_bad[len(xz_bad) // 2] ^= 0xFF
    try:
        for ext, blob in (
            ("data.tar.gz", gzip.compress(raw_t)[:-2048]),
            ("data.tar.xz", bytes(xz_bad)),
        ):
            deb_bad.write_bytes(b"!<arch>\n" + ar_member(ext, blob))
            try:
                moabile.unpack_deb(deb_bad, TMP / "r3_corrupt_out")
                raise AssertionError(f"expected ValueError for truncated {ext}")
            except ValueError as exc:
                assert "corrupt data archive" in str(exc), exc
    finally:
        deb_bad.unlink(missing_ok=True)
        shutil.rmtree(TMP / "r3_corrupt_out", ignore_errors=True)

    # 4. TerminalPane CJK wide chars, >maxlen eviction tracking, inactive resize, ghost column trim
    tp3 = moabile.TerminalPane(StubPanel("tp-r3", cast(moabile.MOABile, mini3)))
    tp3.vt = moabile._TrackingHistoryScreen(20, 3, history=3)
    tp3.stream = moabile.pyte.ByteStream(tp3.vt)
    tp3.stream.feed("日本語\r\n".encode())
    assert "日本語" in tp3.render().plain and "日 本 語" not in tp3.render().plain
    tp3.selection_start, tp3.selection_end = (0, 0), (5, 0)
    assert tp3.get_selected_text() == "日本語"
    tp3.clear_selection()

    # Eviction adjustment while scrolled back and selection shift / clear
    tp3.fd = 999
    tp3.selection_start, tp3.selection_end = (0, 2), (3, 2)
    tp3.history_offset = 1
    with patch("os.read", side_effect=[b"l1\r\nl2\r\nl3\r\n", b"l4\r\nl5\r\n", b"l6\r\nl7\r\n"]):
        tp3._readable()
        assert tp3.history_offset == 2 and tp3.vt.evicted == 0
        tp3._readable()
        assert tp3.history_offset == 3 and tp3.vt.evicted == 1
        assert tp3.selection_start == (0, 1) and tp3.selection_end == (3, 1)
        tp3._readable()
        assert tp3.selection_start is None and tp3.selection_end is None
    tp3.fd = None

    # Width shrink + height grow + further shrink trims restored history columns (no ghost chars)
    tp3.vt = moabile._TrackingHistoryScreen(40, 3, history=10)
    tp3.stream = moabile.pyte.ByteStream(tp3.vt)
    tp3.stream.feed(("A" * 35 + "\r\nline2\r\nline3\r\n" + "B" * 35).encode())
    tp3._resize_vt(3, 20)
    assert all(k < 20 for row in tp3.vt.buffer.values() for k in row), dict(tp3.vt.buffer)
    tp3._resize_vt(5, 20)
    assert all(k < 20 for k in tp3.vt.buffer[0]), dict(tp3.vt.buffer[0])
    # Zero/inactive resize is ignored
    tp3.proc = type("LiveP", (), {"poll": lambda s: None})()
    tp3.add_class("-inactive")
    tp3.on_resize()
    assert tp3.vt.lines == 5 and tp3.vt.columns == 20
    tp3.remove_class("-inactive")
    tp3.proc = None

    # 5. parse_codeshare footer isolation, href-only pager, safe='' search quote, site_pages reset
    html_footer = (
        '<article><h2><a href="/@alice/cool-tool/">Cool</a></h2>'
        '<i class="fa fa-thumbs-o-up"></i> 5</article>'
        '<footer><p>Site footer text ?page=999</p></footer>'
    )
    sc3, pg3 = moabile.parse_codeshare(html_footer)
    assert len(sc3) == 1 and sc3[0].about == "" and pg3 == 1, (sc3, pg3)
    assert not re.search(r"(?<!max-)height:\s*28\b", moabile.PresetsScreen.CSS)
    assert not re.search(r"(?<!max-)height:\s*33\b", moabile.CodeshareScreen.CSS)

    cs3 = moabile.CodeshareScreen(needle="a/b c")
    seen_curl: list[tuple[object, ...]] = []

    async def _cap_curl(*args: object, **_kw: object) -> tuple[int, str]:
        seen_curl.append(args)
        return 0, '<article><h2><a href="/@u/p/">t</a></h2></article><a href="?page=2">2</a>'

    with patch("moabile.sh", side_effect=_cap_curl):
        await cs3.fetch()
    assert any("--proto" in a and "=https" in a and "--max-filesize" in a for a in seen_curl)
    assert any("a%2Fb" in str(x) for a in seen_curl for x in a), seen_curl
    cs3.needle = ""
    cs3.site_pages = 5
    cs3.page = 5
    cs3.browse_pages = {5: []}
    with patch("moabile.sh", return_value=(0, '<article></article><a href="?page=2">2</a>')), \
         patch.object(cs3, "load", lambda: None):
        cs3.action_reload()
    assert cs3.site_pages == 5
    cs3.page = 1
    cs3.browse_pages.clear()
    with patch("moabile.sh", return_value=(0, '<article></article><a href="?page=2">2</a>')):
        await cs3.fetch()
    assert cs3.site_pages == 2

    # 6. AndroidPanel cat_out truncated / valid 0-byte marker & app_pid timeout with numeric serial
    ap3 = moabile.AndroidPanel("0123456789", cast(moabile.MOABile, mini3))
    ap3.root = True
    ap3.package = "com.num.serial"
    dest3 = TMP / "r3_cat_target"
    dest3.write_text("ORIGINAL_INTACT")
    try:
        # Missing marker on rc==0 (adb exec-out lying) must preserve dest3 and return 1
        fake_no_marker = type("Proc", (), {
            "pid": None, "returncode": 0,
            "wait": lambda s: _async_val(None),
            "communicate": lambda s: _async_val((b"", b"")),
        })()
        with patch.object(ap3, "su", new=AsyncMock(return_value=(0, ""))), \
             patch("asyncio.create_subprocess_exec", new=AsyncMock(return_value=fake_no_marker)):
            rc_nm, _ = await ap3.cat_out("/data/file", str(dest3))
            assert rc_nm == 1 and dest3.read_text() == "ORIGINAL_INTACT"

        async def _fake_bad_tail(*argv: object, stdout: Any = None, **_kw: object) -> object:
            stdout.write(b"X" * 64)
            stdout.flush()
            return fake_no_marker

        with patch.object(ap3, "su", new=AsyncMock(return_value=(0, ""))), \
             patch("asyncio.create_subprocess_exec", side_effect=_fake_bad_tail):
            rc_bt, _ = await ap3.cat_out("/data/file_bad_tail", str(dest3))
            assert rc_bt == 1 and dest3.read_text() == "ORIGINAL_INTACT"

        # Valid 0-byte file ends with marker only -> truncates dest3 to 0 bytes cleanly
        async def _fake_empty_ok(*argv: object, stdout: Any = None, **_kw: object) -> object:
            sh_line = str(argv[-1])
            tok = sh_line.split()[-1].strip("'")
            stdout.write(tok.encode())
            stdout.flush()
            return type("Proc", (), {
                "pid": None, "returncode": 0,
                "wait": lambda s: _async_val(None),
                "communicate": lambda s: _async_val((b"", b"")),
            })()

        with patch.object(ap3, "su", new=AsyncMock(return_value=(0, ""))), \
             patch("asyncio.create_subprocess_exec", side_effect=_fake_empty_ok):
            rc_z, msg_z = await ap3.cat_out("/data/empty_real", str(dest3))
            assert rc_z == 0 and "0 bytes" in msg_z and dest3.read_bytes() == b""

        with patch.object(ap3, "adb", new=AsyncMock(return_value=(124, "adb -s 0123456789 timed out after 15s"))):
            assert await ap3.app_pid() is None
    finally:
        dest3.unlink(missing_ok=True)

    # 7. DevicePanel push_as_root cleanup on copy_in fail & cancel + do_purge silent fail + prune_cache RO + _resolve_client_cmd + purge_all_client_venvs
    ap_push = StubPanel("dp-r3", cast(moabile.MOABile, mini3))
    ap_push.staging_dir = "/data/local/tmp"
    rm_cmds: list[str] = []

    async def _rec_rm(cmd: str, **_kw: object) -> tuple[int, str]:
        rm_cmds.append(cmd)
        return 0, ""

    ap_push.run = _rec_rm  # type: ignore[assignment]
    ap_push.copy_in = lambda _l, _r: _async_val((1, "disk full"))  # type: ignore[assignment]
    local_p3 = TMP / "r3_push.txt"
    local_p3.write_text("hi")
    try:
        rc_pf, _ = await ap_push.push_as_root(str(local_p3), "/data/sub/")
        assert rc_pf == 1 and any("rm -rf --" in c for c in rm_cmds)
        rm_cmds.clear()

        async def _cancel_copy(_l: str, _r: str) -> tuple[int, str]:
            raise asyncio.CancelledError

        ap_push.copy_in = _cancel_copy  # type: ignore[assignment]
        try:
            await ap_push.push_as_root(str(local_p3), "/data/sub")
            raise AssertionError("expected CancelledError")
        except asyncio.CancelledError:
            assert any("rm -rf --" in c for c in rm_cmds)
    finally:
        local_p3.unlink(missing_ok=True)

    ap_push.frida_pid = lambda: _async_val(None)  # type: ignore[method-assign]
    ap_push.run = lambda *_a, **_kw: _async_val((1, ""))  # type: ignore[assignment]
    assert await ap_push.do_purge(verbose=True) is False

    # warn_drift on IosPanel falls back to /usr/sbin/frida-server when self.jb == "/var/jb"
    ios3.jb = "/var/jb"
    ios3._detected_server_path = None
    ios3.frida_version = None

    async def _warn_alt_run(c: str, **_kw: object) -> tuple[int, str]:
        return (0, "15.2.2") if c.startswith("/usr/sbin/") else (127, "not found")

    with patch.object(ios3, "_local_frida_version", new=AsyncMock(return_value=("16.5.9", ""))), \
         patch.object(ios3, "run", new=_warn_alt_run):
        await ios3.warn_drift()
    assert ios3.frida_version == "15.2.2" and ios3._detected_server_path == "/usr/sbin/frida-server"
    ios3.jb = ""

    # _resolve_client_cmd ignores unready venv & does not call ensure_client_objection after fresh ensure_client_venv
    v_unready = moabile.client_venv_dir("66.66.66")
    try:
        moabile.client_frida_bin("66.66.66").parent.mkdir(parents=True, exist_ok=True)
        moabile.client_frida_bin("66.66.66").touch()
        ap_push.frida_version = "66.66.66"
        with patch.object(ap_push, "_local_frida_version", new=AsyncMock(return_value=(None, ""))), \
             patch("moabile.ensure_client_venv", new=AsyncMock(return_value=moabile.client_frida_bin("66.66.66"))), \
             patch("moabile.ensure_client_objection", new=AsyncMock()) as m_eco:
            assert await ap_push.get_objection_cmd() == "objection"
            assert not m_eco.called
    finally:
        shutil.rmtree(v_unready, ignore_errors=True)

    # purge_all_client_venvs skips active versions + prune_cache swallows OSError on readonly iterdir
    v_act = moabile.client_venv_dir("65.0.0")
    try:
        v_act.mkdir(parents=True, exist_ok=True)
        assert await moabile.purge_all_client_venvs(["65.0.0"]) == 0
        assert v_act.exists()
    finally:
        shutil.rmtree(v_act, ignore_errors=True)

    ro_cache = TMP / "r3_ro_cache"
    ro_cache.mkdir(exist_ok=True)
    stale_ro = ro_cache / "stale_file"
    stale_ro.write_text("x")
    with patch.object(moabile, "CACHE", ro_cache), \
         patch.object(moabile, "CLIENTS_CACHE", ro_cache / "clients"), \
         patch.object(Path, "unlink", side_effect=PermissionError("ro")):
        await moabile.DevicePanel.prune_cache("16.5.9")
    shutil.rmtree(ro_cache, ignore_errors=True)

    # 8. IosPanel control_path cross-user isolation, Batch=no ControlMaster, keepalive, set_login, address, mirror_ready, tunnel_up/master_up detach
    ios3.ssh_host, ios3.ssh_port = "192.168.1.50", 22
    ios3.ssh_user = "mobile"
    cp_mob = ios3.control_path()
    ios3.ssh_user = "root"
    cp_root = ios3.control_path()
    assert cp_mob != cp_root
    assert "ControlMaster=no" in ios3.ssh_argv("id", batch=True)
    assert "ControlPersist=30" not in ios3.ssh_argv("id", batch=True)
    assert "ServerAliveInterval=15" in ios3.ssh_argv("-M", "-N", batch=False)
    assert "ServerAliveCountMax=3" in ios3.ssh_argv("-M", "-N", batch=False)

    # address skips GNU 255.0.0.0 & CIDR prefix
    assert await ios3.address({"ip": ["lo0: inet 127.0.0.1 netmask 255.0.0.0", "en0: inet 192.168.1.42"]}) == "192.168.1.42"
    assert await ios3.address({"ip": ["en0   1500  192.168.1.128/25  192.168.1.140"]}) == "192.168.1.140"

    # mirror_ready checks /var/jb/usr/bin/ioscpyd even when jb == ""
    ios3.jb = ""
    seen_mr: list[str] = []

    async def _cap_mr_run(c: str, **_kw: object) -> tuple[int, str]:
        seen_mr.append(c)
        return 0, ""

    with patch.object(ios3, "master_up", new=AsyncMock(return_value=True)), \
         patch.object(ios3, "run", new=_cap_mr_run):
        assert (await ios3.mirror_ready())[0] is True
    assert any("/var/jb/usr/bin/ioscpyd" in c for c in seen_mr), seen_mr

    # master_up / tunnel_up detach guards never leave tunnel or master alive
    ios3._shutting_down = True
    assert await ios3.master_up() is False
    assert await ios3.tunnel_up() is False
    ios3._shutting_down = False
    ap_push._shutting_down = True
    ap_push.start_tool(["echo"], "ignored")
    with patch.object(mini3, "push_screen_wait", new=AsyncMock(return_value=True)), \
         patch.object(ap_push, "do_purge", new=AsyncMock()) as m_dp_sd:
        await ap_push.purge_frida()
        assert not m_dp_sd.called

    ios3.ssh_host, ios3.ssh_port = "127.0.0.1", 0
    with patch.object(moabile.DevicePanel, "still_attached", new_callable=PropertyMock, side_effect=[True, False]):
        async with ios3.master_lock:
            pass
        assert await ios3.master_up() is False
    with patch.object(moabile.DevicePanel, "still_attached", new_callable=PropertyMock, side_effect=[True, True, True, False]):
        ios3.pick_port = lambda: True  # type: ignore[method-assign]
        with patch("moabile.iproxy_argv", new=AsyncMock(return_value=["true"])):
            assert await ios3.tunnel_up() is False

    # tunnel_up reaping on wait-loop detach & post-timeout detach & post-open_master detach
    fake_tun = MagicMock(pid=None)
    fake_tun.poll.side_effect = [None, None, None]
    with patch.object(moabile.DevicePanel, "still_attached", new_callable=PropertyMock, side_effect=[True, True, False, False]), \
         patch("subprocess.Popen", return_value=fake_tun), \
         patch("asyncio.sleep", new=AsyncMock()), \
         patch("moabile.iproxy_argv", new=AsyncMock(return_value=["true"])), \
         patch("moabile._reap_force") as m_reap3:
        assert await ios3.tunnel_up() is False
        assert ios3.tunnel is None and m_reap3.called

    # tunnel_up else branch (timeout) clears self.tunnel before reaping
    fake_tun2 = MagicMock(pid=None)
    fake_tun2.poll.return_value = None
    with patch.object(moabile, "TUNNEL_TICKS", 1), \
         patch.object(moabile, "port_listening", return_value=False), \
         patch.object(moabile.DevicePanel, "still_attached", new_callable=PropertyMock, return_value=True), \
         patch("subprocess.Popen", return_value=fake_tun2), \
         patch("asyncio.sleep", new=AsyncMock()), \
         patch("moabile.iproxy_argv", new=AsyncMock(return_value=["true"])), \
         patch("moabile._reap_force"):
        assert await ios3.tunnel_up() is False
        assert ios3.tunnel is None

    # master_up drops newly opened master if detached after open_master()
    ios3.master_said = False
    with patch.object(ios3, "tunnel_up", new=AsyncMock(return_value=True)), \
         patch.object(ios3, "open_master", new=AsyncMock(return_value="")), \
         patch.object(ios3, "drop_master", new=AsyncMock()) as m_dm1, \
         patch.object(moabile.DevicePanel, "still_attached", new_callable=PropertyMock, side_effect=[True, True, True, False]):
        assert await ios3.master_up() is False
        assert m_dm1.await_count == 1
    with patch.object(ios3, "tunnel_up", new=AsyncMock(return_value=True)), \
         patch.object(ios3, "open_master", new=AsyncMock(side_effect=["refused", ""])), \
         patch.object(ios3, "drop_master", new=AsyncMock()) as m_dm2, \
         patch.object(mini3, "push_screen_wait", new=AsyncMock(return_value="newpw")), \
         patch.object(moabile.DevicePanel, "still_attached", new_callable=PropertyMock, side_effect=[True, True, True, True, True, False]):
        assert await ios3.master_up() is False
        assert m_dm2.await_count == 1

    # _drain_master removes stale fd even when master_fd is None (no 100% CPU epoll spin)
    ios3.master_fd = None
    fake_loop3 = MagicMock()
    with patch("asyncio.get_running_loop", return_value=fake_loop3):
        ios3._drain_master(999)
    fake_loop3.remove_reader.assert_called_once_with(999)

    # _server_version_candidates uses cached _detected_server_path; warn_drift logs ready isolated venv
    ios3._detected_server_path = "/var/jb/usr/sbin/frida-server"
    assert ios3._server_version_candidates() == ["/var/jb/usr/sbin/frida-server"]
    written_drift: list[str] = []
    with patch.object(ios3, "_local_frida_version", new=AsyncMock(return_value=("16.5.9", "16.5.9"))), \
         patch.object(ios3, "run", new=AsyncMock(return_value=(0, "15.2.2"))), \
         patch("moabile.client_venv_ready", return_value=True), \
         patch.object(ios3, "write", side_effect=written_drift.append):
        await ios3.warn_drift()
    assert any("using isolated client 15.2.2" in w for w in written_drift), written_drift
    ios3._detected_server_path = None

    # 9. Mounted checks: FilesScreen action_rename nav race, relative DeviceList.is_dir, MOABile startup/rescan/toggle
    app3 = moabile.MOABile()
    with patch.object(moabile.MOABile, "startup"):
        async with app3.run_test() as p3:
            # Relative DeviceList.is_dir + _handle_chose without path doubling
            dp_fs3 = StubPanel("fs-r3", app3)
            ran_fs3: list[str] = []
            dp_fs3.run = lambda c, **_kw: (ran_fs3.append(c), _async_val((0, "")))[1]  # type: ignore[assignment]
            await app3.screen.mount(dp_fs3)
            await p3.pause()
            fs3 = moabile.FilesScreen(dp_fs3)
            await app3.push_screen(fs3)
            await p3.pause()
            fs3.device.path = "tmp"
            await fs3._handle_chose.__wrapped__(fs3, moabile.FileList.Chose(fs3.device, "tmp/sublink"))
            assert any("test -d tmp/sublink" in c for c in ran_fs3), ran_fs3

            # action_rename aborts cleanly if side.path changes during AskScreen or before rename
            async def _nav_during_ask(_scr: object) -> str:
                fs3.device.path = "/other"
                return "renamed"

            with patch.object(fs3, "file_at_cursor", return_value=(fs3.device, "tmp/file")), \
                 patch.object(app3, "push_screen_wait", side_effect=_nav_during_ask), \
                 patch.object(fs3.device, "rename", new=AsyncMock()) as m_ren_nav1:
                await fs3.action_rename.__wrapped__(fs3)
                assert not m_ren_nav1.called

            fs3.device.path = "/dirA"

            async def _nav_during_isdir(_n: str) -> bool:
                fs3.device.path = "/dirB"
                return False

            with patch.object(fs3, "file_at_cursor", return_value=(fs3.device, "/dirA/file")), \
                 patch.object(app3, "push_screen_wait", new=AsyncMock(return_value="renamed")), \
                 patch.object(fs3.device, "is_dir", side_effect=_nav_during_isdir), \
                 patch.object(fs3.device, "exists", new=AsyncMock()) as m_ex_nav2, \
                 patch.object(fs3.device, "rename", new=AsyncMock()) as m_ren_nav2:
                await fs3.action_rename.__wrapped__(fs3)
                assert not m_ex_nav2.called and not m_ren_nav2.called

            app3.pop_screen()
            await p3.pause()

            # toggle_panel ignores _shutting_down panel; refresh_devices renders sidebar before slow toggle_panel
            dp_fs3._shutting_down = True
            await app3.toggle_panel("fs-r3")
            assert app3.panel("fs-r3") is dp_fs3
            dp_fs3._shutting_down = False

            # action_rescan isolates failing panel via return_exceptions=True
            p_ok3 = StubPanel("res-ok3", app3)
            p_bad3 = StubPanel("res-bad3", app3)
            p_ok3.load_packages = lambda: _async_val(None)  # type: ignore[assignment]

            async def _boom_load() -> None:
                raise RuntimeError("boom")

            p_bad3.load_packages = _boom_load  # type: ignore[assignment]
            app3._ticking = False
            with patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[p_ok3, p_bad3]), \
                 patch.object(app3, "refresh_devices", new=AsyncMock()), \
                 patch.object(p_bad3, "fail") as m_fail3:
                await moabile.MOABile.action_rescan.__wrapped__(app3)
                assert m_fail3.called

            # refresh_devices(auto_open=True) renders rows before awaiting toggle_panel
            saw_rows_before_toggle = False
            orig_tog = app3.toggle_panel

            async def _chk_rows_then_abort(serial: str) -> None:
                nonlocal saw_rows_before_toggle
                saw_rows_before_toggle = bool(app3.serials == [serial])

            app3.serials, app3.waiting, app3.kinds = [], [], {}
            with patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[]), \
                 patch.object(app3, "attached", new=AsyncMock(return_value=({"auto-1": "android"}, []))), \
                 patch.object(app3, "toggle_panel", side_effect=_chk_rows_then_abort):
                await app3.refresh_devices(auto_open=True)
            assert saw_rows_before_toggle is True
            app3.toggle_panel = orig_tog  # type: ignore[method-assign]
            await dp_fs3.remove()
            tok3 = active_app.set(app3)
            active_app.reset(tok3)

    print("PASS round-3 audit regressions")


async def test_audit_round4_regressions() -> None:
    """Behavioral regression checks for all round-4 audit fixes."""
    from textual._context import active_app

    mini4 = _MiniApp()
    tok4 = active_app.set(cast(moabile.MOABile, mini4))
    try:
        # 1. Textual >= 6.11 floor matches @on(events.TextSelected) usage across packaging/docs/CI
        assert '"textual>=6.11"' in (STARTED_IN / "pyproject.toml").read_text()
        assert "textual>=6.11" in (STARTED_IN / "requirements.txt").read_text()
        assert "Textual 6.11 or newer" in (STARTED_IN / "README.md").read_text()
        wf4 = (STARTED_IN / ".github/workflows/publish.yml").read_text()
        assert '"textual>=6.11"' in wf4 and '"textual==6.11.0"' in wf4

        # 2. _extract_tar_safe preserves pre-existing host file if tar truncates mid-file
        t4_trunc = TMP / "r4_trunc_tar"
        try:
            t4_trunc.mkdir()
            (t4_trunc / "secret.db").write_bytes(b"ORIGINAL_INTACT")
            full_tar = _make_tar([("secret.db", b"Z" * 4096, tarfile.REGTYPE, "", 0o644)])
            trunc_tar = full_tar[:1536]
            with tarfile.open(fileobj=io.BytesIO(trunc_tar), mode="r:") as tf:
                try:
                    moabile._extract_tar_safe(tf, t4_trunc)
                    raise AssertionError("expected tarfile truncation error")
                except (tarfile.TarError, EOFError, OSError):
                    pass
            assert (t4_trunc / "secret.db").read_bytes() == b"ORIGINAL_INTACT"
            assert not list(t4_trunc.glob(".moabile-tar-*")), list(t4_trunc.iterdir())
        finally:
            shutil.rmtree(t4_trunc, ignore_errors=True)

        # 3. safe_killpg(own_group=True) kills surviving group children after leader exits
        mark4 = "9" + "1732"
        rc4, _ = await moabile.sh("sh", "-c", f"sleep {mark4} & exit 0", timeout=0.3)
        assert rc4 == 124
        await asyncio.sleep(0.2)
        _, surv4 = await moabile.sh("pgrep", "-af", f"[s]leep {mark4}")
        assert not [
            ln for ln in surv4.splitlines() if ln.split(maxsplit=1)[1:] == [f"sleep {mark4}"]
        ], surv4
        with patch("os.getpgid", side_effect=ProcessLookupError()), patch("os.killpg") as mkp4:
            moabile.safe_killpg(43210, signal.SIGKILL, own_group=True)
            mkp4.assert_called_once_with(43210, signal.SIGKILL)
        with patch("os.getpgid", side_effect=PermissionError()):
            moabile.safe_killpg(43211, signal.SIGKILL, own_group=True)

        # 4. purge_all_client_venvs ignores non-'frida-' dirs & re-checks active versions per step
        d_non = moabile.CLIENTS_CACHE / "unrelated-dir"
        v_p1, v_p2 = moabile.client_venv_dir("94.1.0"), moabile.client_venv_dir("94.2.0")
        shutil.rmtree(moabile.CLIENTS_CACHE, ignore_errors=True)
        try:
            d_non.mkdir(parents=True)
            v_p1.mkdir(parents=True)
            v_p2.mkdir(parents=True)
            orig_rm4 = shutil.rmtree
            removed_order4: list[Path] = []

            def _rm_and_activate(path: object, **kw: object) -> None:
                p = Path(str(path))
                removed_order4.append(p)
                if len(removed_order4) == 1:
                    other = "94.2.0" if p == v_p1 else "94.1.0"
                    moabile._ACTIVE_FRIDA_VERSIONS[other] = 1
                orig_rm4(str(path), **kw)  # type: ignore[call-overload]

            with patch("shutil.rmtree", side_effect=_rm_and_activate):
                assert await moabile.purge_all_client_venvs() == 1
            surv4_v = v_p2 if removed_order4 == [v_p1] else v_p1
            assert d_non.is_dir() and surv4_v.is_dir()
        finally:
            moabile._ACTIVE_FRIDA_VERSIONS.pop("94.1.0", None)
            moabile._ACTIVE_FRIDA_VERSIONS.pop("94.2.0", None)
            shutil.rmtree(d_non, ignore_errors=True)
            shutil.rmtree(v_p1, ignore_errors=True)
            shutil.rmtree(v_p2, ignore_errors=True)

        # 5. TerminalPane._spawn skips focus if -inactive; LogPane.write shifts start==end; dump_sections escapes key
        tp4_owner = StubPanel("tp4-owner", cast(moabile.MOABile, mini4))
        tp4 = moabile.TerminalPane(tp4_owner)
        tp4_owner._panes = [tp4]
        tp4.starting = True
        tp4.add_class("-inactive")
        try:
            with patch.object(
                moabile.TerminalPane, "is_attached", new_callable=PropertyMock, return_value=True,
            ), patch.object(tp4, "focus") as m_foc4:
                tp4._spawn(["sh", "-c", "sleep 0.2"])
                assert not m_foc4.called
        finally:
            tp4.stop()

        lp4 = moabile.LogPane(max_lines=3)
        lp4.selection_start = (2, 4)
        lp4.selection_end = (2, 4)
        with patch.object(moabile.RichLog, "write", side_effect=lambda *a, **k: setattr(lp4, "_start_line", lp4._start_line + 2)):
            lp4.write("overflow")
        assert lp4.selection_start == (2, 2) and lp4.selection_end == (2, 2)

        dumped4: list[str] = []
        with patch.object(tp4_owner, "write", side_effect=dumped4.append):
            tp4_owner.dump_sections({"@[red]": ["bad[/]"]}, 8)
        assert any("@\\[red]" in ln for ln in dumped4), dumped4

        # 6. HostList absolute path normalization; DeviceList silent error text; Android -prefixed paths/errors
        hl4 = moabile.HostList("-rel_dir")
        assert os.path.isabs(hl4.path)
        with patch.object(hl4, "reload"):
            hl4.go("-another_rel")
        assert os.path.isabs(hl4.path)

        dp4 = StubPanel("dl4", cast(moabile.MOABile, mini4))
        with patch.object(dp4, "run", new=AsyncMock(return_value=(2, ""))):
            dl4 = moabile.DeviceList(dp4)
            assert await dl4.delete("/tmp/f") == (2, "delete failed (exit 2)")
            assert await dl4.rename("/tmp/f", "g") == (2, "rename failed (exit 2)")

        ap4 = moabile.AndroidPanel("emu-r4", cast(moabile.MOABile, mini4))
        ap4.root = False
        seen_adb4: list[tuple[object, ...]] = []

        async def _rec_adb4(*a: object, **_kw: object) -> tuple[int, str]:
            seen_adb4.append(a)
            return 0, "ok"

        with patch.object(ap4, "adb", side_effect=_rec_adb4):
            await ap4.copy_in("-src.txt", "-dst.txt")
            await ap4.pull("-rem.txt", "-loc.txt")
            await ap4.install("-app.apk")
        assert ("push", "./-src.txt", "./-dst.txt") in seen_adb4
        assert ("pull", "./-rem.txt", "./-loc.txt") in seen_adb4
        assert ("install", "-r", "./-app.apk") in seen_adb4

        ap4.packages = ["com.old.app"]
        with patch.object(ap4, "adb", new=AsyncMock(return_value=(1, "device offline"))):
            await ap4.load_packages()
        assert ap4.packages == []
        with patch.object(
            ap4, "adb",
            new=AsyncMock(return_value=(0, "java.lang.SecurityException\npackage:com.real.app\n")),
        ):
            await ap4.load_packages()
        assert ap4.packages == ["com.real.app"], ap4.packages
        ap4.package = "com.real.app"
        with patch.object(ap4, "adb", new=AsyncMock(return_value=(0, "** Monkey aborted due to error."))):
            assert await ap4.launch_app() is False

        # 7. push_as_root omits untrusted name from staged path & uses timeout=600
        seen_move4: list[tuple[str, float]] = []
        seen_stage4: list[str] = []

        async def _rec_copy4(local: str, remote: str) -> tuple[int, str]:
            seen_stage4.append(remote)
            return 0, "ok"

        async def _rec_run4(cmd: str, timeout: float = 15, **_kw: object) -> tuple[int, str]:
            seen_move4.append((cmd, timeout))
            return 0, "ok"

        ap4.root = True
        bad_name_f = TMP / "a;id $(x).txt"
        bad_name_f.write_text("hi")
        try:
            with patch.object(ap4, "copy_in", side_effect=_rec_copy4), \
                 patch.object(ap4, "run", side_effect=_rec_run4):
                rc_pr4, _ = await ap4.push_as_root(str(bad_name_f), "/data/local/dest", as_dir=True)
            assert rc_pr4 == 0
            assert re.fullmatch(r"/data/local/tmp/\.moabile-\d+-[0-9a-f]{8}", seen_stage4[-1])
            assert any("mv --" in c and t == 600 for c, t in seen_move4), seen_move4
        finally:
            bad_name_f.unlink(missing_ok=True)

        # 8. CodeshareScreen action_reload preserves site_pages & overflow-y: auto; PresetsScreen guards
        assert moabile.parse_codeshare('<a href="?page=0">0</a>')[1] == 1
        assert "overflow-y: auto;" in moabile.CodeshareScreen.CSS
        cs4 = moabile.CodeshareScreen()
        cs4.site_pages, cs4.pages, cs4.page = 5, 5, 1
        with patch.object(cs4, "load"):
            cs4.action_reload()
        assert cs4.site_pages == 5
        with patch.object(cs4, "load"):
            cs4.action_next()
        assert cs4.page == 2
        with patch.object(
            cs4, "_fetch_html",
            new=AsyncMock(return_value='<article><h2><a href="/@u/p2/">p2</a></h2></article>'),
        ):
            fetched_p2 = await cs4.fetch()
            assert len(fetched_p2 or []) == 1 and fetched_p2 is not None and fetched_p2[0].slug == "u/p2"

        p4_dir = TMP / "r4_presets_dir"
        try:
            with patch.object(moabile, "PRESETS", p4_dir / "presets.json"), \
                 patch("os.replace", side_effect=OSError("ro fs")), \
                 patch.object(Path, "unlink", side_effect=OSError("unlink fail")):
                err_wp4 = moabile._write_presets({"frida": {"p": "-l x.js"}, "objection": {}})
                assert err_wp4 is not None and "ro fs" in err_wp4
        finally:
            shutil.rmtree(p4_dir, ignore_errors=True)

        ps4 = moabile.PresetsScreen("frida")
        with patch.object(ps4, "refresh_list", new=AsyncMock()):
            await ps4.on_mount()

        # 9. DevicePanel: do_purge preserves version on rm fail; mirror_starting protects mirror; download 404 vs err
        ap4._detected_server_path = "/data/local/tmp/frida-server"
        ap4.frida_version = "16.5.9"
        ap4.frida_pid = lambda: _async_val(None)  # type: ignore[method-assign]
        ap4.run = lambda *_a, **_kw: _async_val((1, "read-only"))  # type: ignore[assignment]
        assert await ap4.do_purge(verbose=False) is False
        assert ap4._detected_server_path == "/data/local/tmp/frida-server"
        assert ap4.frida_version == "16.5.9"

        ap4._mirror_starting = True
        ap4.mirror = cast(subprocess.Popen[Any], type("DeadMir", (), {"poll": lambda s: 1})())
        ap4.stats = AsyncMock(return_value={"batt": "50"})  # type: ignore[method-assign]
        await ap4.refresh_stats()
        assert ap4.mirror is not None
        ap4._mirror_starting = False
        ap4.mirror = None

        cached_arm = moabile.CACHE / "frida-server-94.9.0-android-arm"
        cached_arm.parent.mkdir(parents=True, exist_ok=True)
        cached_arm.write_bytes(b"X" * moabile.MIN_SERVER_BYTES)
        bad_arm64 = moabile.CACHE / "frida-server-94.9.0-android-arm64"
        bad_arm64.write_bytes(b"tiny")
        try:
            # Network error (not 404) must NOT fall back to 32-bit cached arm
            with patch("moabile.sh", return_value=(7, "curl: (7) network down")):
                res_net = await ap4._fetch_arch_file(
                    "94.9.0", ["arm64", "arm"],
                    lambda a: f"frida-server-94.9.0-android-{a}",
                    lambda a: f"https://example/{a}",
                )
                assert res_net is None
            # HTTP 404 DOES fall back to secondary arch (after stat OSError fallback)
            orig_stat4 = Path.stat

            def _stat_err_arm64(p: Path, *, follow_symlinks: bool = True) -> Any:
                if p == bad_arm64:
                    raise OSError("EIO")
                return orig_stat4(p, follow_symlinks=follow_symlinks)

            with patch.object(Path, "stat", _stat_err_arm64), \
                 patch("moabile.sh", return_value=(22, "curl: (22) HTTP error 404")):
                res_404 = await ap4._fetch_arch_file(
                    "94.9.0", ["arm64", "arm"],
                    lambda a: f"frida-server-94.9.0-android-{a}",
                    lambda a: f"https://example/{a}",
                )
                assert res_404 == ("arm", cached_arm)
        finally:
            cached_arm.unlink(missing_ok=True)
            bad_arm64.unlink(missing_ok=True)

        # _ensure_frida_locked: detach after server_files, local.stat OSError, detach before launch_server
        async def _prep_ensure(p: moabile.DevicePanel, payload: list[tuple[Path, str]]) -> None:
            p_any = cast(Any, p)
            p.props["ro.product.cpu.abi"] = "arm64-v8a"
            p_any.check_art_module = AsyncMock(return_value=True)
            p_any.frida_pid = AsyncMock(return_value=None)
            p_any.frida_blocker = AsyncMock(return_value=None)
            p_any._local_frida_version = AsyncMock(return_value=("16.5.9", "16.5.9"))
            p_any.server_bytes = AsyncMock(return_value=None)
            p_any.server_files = AsyncMock(return_value=payload)
            p_any.do_purge = AsyncMock(return_value=True)
            p_any.push = AsyncMock(return_value=(0, "ok"))
            p_any.run = AsyncMock(return_value=(0, "ok"))
            p_any.launch_server = AsyncMock(return_value=True)

        good_srv4 = TMP / "r4_srv_ok"
        good_srv4.write_bytes(b"12345678")
        try:
            async def _sf_detaches(_v: str, _a: str) -> list[tuple[Path, str]]:
                ap4._shutting_down = True
                return [(good_srv4, "/data/local/tmp/frida-server")]

            await _prep_ensure(ap4, [(good_srv4, "/data/local/tmp/frida-server")])
            cast(Any, ap4).server_files = _sf_detaches
            with patch.object(mini4, "push_screen_wait", new=AsyncMock(return_value=True)):
                assert await ap4._ensure_frida_locked() is False
                assert not cast(Any, ap4).do_purge.called
            ap4._shutting_down = False

            await _prep_ensure(ap4, [(Path("/nonexistent_frida_r4"), "/data/local/tmp/frida-server")])
            with patch.object(mini4, "push_screen_wait", new=AsyncMock(return_value=True)):
                assert await ap4._ensure_frida_locked() is False
                assert cast(Any, ap4).do_purge.await_count == 2

            async def _run_detaches(_cmd: str) -> tuple[int, str]:
                ap4._shutting_down = True
                return 0, "ok"

            await _prep_ensure(ap4, [(good_srv4, "/data/local/tmp/frida-server")])
            cast(Any, ap4).run = _run_detaches
            with patch.object(mini4, "push_screen_wait", new=AsyncMock(return_value=True)):
                assert await ap4._ensure_frida_locked() is False
                assert not cast(Any, ap4).launch_server.called
        finally:
            ap4._shutting_down = False
            ap4.props.pop("ro.product.cpu.abi", None)
            good_srv4.unlink(missing_ok=True)

        # 10. IosPanel: open_master pre-spawn cancel & drain prompt/multi-chunk, tunnel_up cancel, clear_app_data
        ios4 = moabile.IosPanel("ios-r4", cast(moabile.MOABile, mini4))
        sock4 = Path(ios4.control_path())
        sock4.parent.mkdir(parents=True, exist_ok=True)
        sock4.write_text("stale")

        async def _sh_exit_bumps(*_a: object, **_kw: object) -> tuple[int, str]:
            ios4._conn_gen += 1
            return 0, ""

        with patch("moabile.sh", side_effect=_sh_exit_bumps), patch("moabile.spawn_on_pty") as m_pty4:
            assert await ios4.open_master("alpine") == "ssh cancelled"
            assert not m_pty4.called
        sock4.unlink(missing_ok=True)

        p4, s4 = moabile.pty.openpty()
        os.close(s4)
        poll_calls4 = 0

        def _poll4() -> int | None:
            nonlocal poll_calls4
            poll_calls4 += 1
            return None if poll_calls4 == 1 else 1

        orig_os_read4 = os.read
        read_chunks4 = iter([
            b"mobile@127.0.0.1's password: ",
            b"",
            b"X" * 70000 + b"\nPermission denied (my_secret_pw)\n",
        ])

        def _fake_pty_read4(fd: int, n: int) -> bytes:
            if fd == p4:
                return next(read_chunks4, b"")
            return orig_os_read4(fd, n)

        fake_p4 = type(
            "P4", (), {"pid": None, "poll": staticmethod(_poll4), "wait": lambda _s, timeout=None: 1},
        )()
        with patch("moabile.spawn_on_pty", return_value=(fake_p4, p4)), \
             patch("moabile.echo_off", return_value=True), \
             patch.object(ios4, "master_alive", new=AsyncMock(return_value=False)), \
             patch("os.read", side_effect=_fake_pty_read4), \
             patch("moabile._reap_force"):
            res_pw4 = await ios4.open_master("my_secret_pw")
            assert "Permission denied (***)" in res_pw4 and "my_secret_pw" not in res_pw4, res_pw4

        # tunnel_up cancellation clears self.tunnel and kills/reaps iproxy
        real_tun4 = await asyncio.to_thread(
            subprocess.Popen, ["sleep", "20"], start_new_session=True,
        )
        ios4.pick_port = lambda: True  # type: ignore[method-assign]
        with patch("moabile.iproxy_argv", new=AsyncMock(return_value=["iproxy"])), \
             patch("subprocess.Popen", return_value=real_tun4):
            tun_task4 = asyncio.create_task(ios4.tunnel_up())
            await asyncio.sleep(0.05)
            tun_task4.cancel()
            try:
                await tun_task4
                raise AssertionError("expected CancelledError")
            except asyncio.CancelledError:
                pass
        assert ios4.tunnel is None and real_tun4.poll() is not None

        # clear_app_data runs app_pid() before reading proc_name
        ios4.package, ios4.proc_name = "com.r4.app", ""

        async def _pid_loads_name() -> None:
            ios4.proc_name = "LoadedExec"

        ios4.app_pid = _pid_loads_name  # type: ignore[method-assign]
        ios4.bundle_dir = lambda **_kw: _async_val("")  # type: ignore[assignment]
        ios4.all_data_dirs = lambda **_kw: _async_val(["/var/mobile/Containers/Data/Application/U4"])  # type: ignore[assignment]
        ios4.app_group_dirs = lambda **_kw: _async_val([])  # type: ignore[assignment]
        ios4.run = lambda *_a, **_kw: _async_val((0, "ok"))  # type: ignore[assignment]
        with patch.object(
            moabile.IosPanel, "_clear_app_plan", wraps=moabile.IosPanel._clear_app_plan,
        ) as m_cap4:
            assert await ios4.clear_app_data() is True
            assert m_cap4.call_args[0][1] == "LoadedExec"

        # 11. Mounted: action_rescan on rooted IosPanel with master_said, FilesScreen guards, DevicePanel.on_unmount
        app4 = moabile.MOABile()
        live_proc4 = await asyncio.to_thread(
            subprocess.Popen, ["sleep", "30"], start_new_session=True,
        )
        try:
            with patch.object(moabile.MOABile, "startup"):
                async with app4.run_test() as pilot4:
                    # Rooted IosPanel with master_said=True clears master_said & refreshes stats on action_rescan
                    ios_res4 = moabile.IosPanel("ios-res4", app4)
                    ios_res4.root, ios_res4.master_said = True, True
                    ios_res4.refresh_stats = AsyncMock()  # type: ignore[method-assign]
                    ios_res4.load_packages = lambda: _async_val(None)  # type: ignore[assignment]
                    app4._ticking = False
                    with patch.object(moabile.MOABile, "panels", new_callable=PropertyMock, return_value=[ios_res4]), \
                         patch.object(app4, "refresh_devices", new=AsyncMock()):
                        await cast(Any, moabile.MOABile.action_rescan).__wrapped__(app4)
                    assert ios_res4.master_said is False and ios_res4.refresh_stats.await_count == 1

                    # FilesScreen: detached panel fails _still_open; symlink source blocked in action_rename; transfer nav abort
                    dp_fs4 = StubPanel("fs-r4", app4)
                    dp_fs4.run = lambda *_a, **_kw: _async_val((0, ""))  # type: ignore[assignment]
                    await app4.screen.mount(dp_fs4)
                    dp_fs4.mirror = live_proc4  # will be cleaned up automatically by DevicePanel.on_unmount on exit!
                    await pilot4.pause()
                    fs4 = moabile.FilesScreen(dp_fs4)
                    await app4.push_screen(fs4)
                    await pilot4.pause()

                    assert fs4._still_open() is True
                    dp_fs4._shutting_down = True
                    assert fs4._still_open() is False
                    dp_fs4._shutting_down = False

                    with patch.object(fs4, "file_at_cursor", return_value=(fs4.device, "/tmp/symdir")), \
                         patch.object(fs4.device, "is_dir", new=AsyncMock(return_value=True)), \
                         patch.object(app4, "push_screen_wait", new=AsyncMock()) as m_ask4:
                        await cast(Any, fs4.action_rename).__wrapped__(fs4)
                        assert not m_ask4.called

                    fs4.device.path = "/d1"

                    async def _nav_on_src_isdir(_n: str) -> bool:
                        fs4.device.path = "/d2"
                        return False

                    with patch.object(fs4, "file_at_cursor", return_value=(fs4.device, "/d1/f")), \
                         patch.object(fs4.device, "is_dir", side_effect=_nav_on_src_isdir), \
                         patch.object(app4, "push_screen_wait", new=AsyncMock()) as m_ask4b:
                        await cast(Any, fs4.action_rename).__wrapped__(fs4)
                        assert not m_ask4b.called

                    # action_rename: destination name is a directory; side.path changes during dest is_dir()
                    fs4.device.path = "/d1"
                    ren_notes4: list[str] = []
                    with patch.object(fs4, "file_at_cursor", return_value=(fs4.device, "/d1/f")), \
                         patch.object(fs4.device, "is_dir", new=AsyncMock(side_effect=[False, True])), \
                         patch.object(app4, "push_screen_wait", new=AsyncMock(return_value="newdir")), \
                         patch.object(fs4, "notify", side_effect=lambda msg, **_k: ren_notes4.append(str(msg))), \
                         patch.object(fs4.device, "exists", new=AsyncMock()) as m_ex4d:
                        await cast(Any, fs4.action_rename).__wrapped__(fs4)
                        assert any("is a directory here" in n for n in ren_notes4), ren_notes4
                        assert not m_ex4d.called

                    async def _nav_on_dst_isdir(n: str) -> bool:
                        if n == "newfile":
                            fs4.device.path = "/d3"
                        return False

                    fs4.device.path = "/d1"
                    with patch.object(fs4, "file_at_cursor", return_value=(fs4.device, "/d1/f")), \
                         patch.object(fs4.device, "is_dir", side_effect=_nav_on_dst_isdir), \
                         patch.object(app4, "push_screen_wait", new=AsyncMock(return_value="newfile")), \
                         patch.object(fs4.device, "exists", new=AsyncMock()) as m_ex4n:
                        await cast(Any, fs4.action_rename).__wrapped__(fs4)
                        assert not m_ex4n.called

                    # transfer: dest_side.path changes during exists() -> abort before confirm
                    fs4.host.path = "/h1"

                    async def _nav_on_exists(_n: str) -> bool:
                        fs4.host.path = "/h2"
                        return True

                    with patch.object(fs4.host, "exists", side_effect=_nav_on_exists), \
                         patch.object(app4, "push_screen_wait", new=AsyncMock()) as m_conf4:
                        await cast(Any, fs4.transfer).__wrapped__(fs4, "pull", "/d1/file")
                        assert not m_conf4.called

                    # transfer: closed during overwrite ConfirmScreen -> no false overwrite-cancelled log
                    fs4.host.path = "/h1"
                    writes4: list[str] = []
                    with patch.object(fs4.host, "exists", new=AsyncMock(return_value=True)), \
                         patch.object(app4, "push_screen_wait", new=AsyncMock(return_value=False)), \
                         patch.object(fs4, "_still_open", side_effect=[True, False]), \
                         patch.object(dp_fs4, "write", side_effect=writes4.append):
                        await cast(Any, fs4.transfer).__wrapped__(fs4, "pull", "/d1/file")
                        assert not writes4, writes4

                    # transfer: dest_side.path changes during ConfirmScreen -> abort before pull
                    fs4.host.path = "/h1"

                    async def _nav_on_confirm(_scr: object) -> bool:
                        fs4.host.path = "/h2"
                        return True

                    with patch.object(fs4.host, "exists", new=AsyncMock(return_value=False)), \
                         patch.object(app4, "push_screen_wait", side_effect=_nav_on_confirm), \
                         patch.object(dp_fs4, "pull", new=AsyncMock()) as m_pull4:
                        await cast(Any, fs4.transfer).__wrapped__(fs4, "pull", "/d1/file")
                        assert not m_pull4.called

                    app4.pop_screen()
                    await pilot4.pause()
                    # Do NOT call dp_fs4.shutdown() — verify exiting run_test() runs DevicePanel.on_unmount!
            assert live_proc4.poll() is not None, "DevicePanel.on_unmount did not reap live process"
        finally:
            if live_proc4.poll() is None:
                live_proc4.kill()
                live_proc4.wait()
            tok_restore = active_app.set(app4)
            active_app.reset(tok_restore)
    finally:
        active_app.reset(tok4)

    print("PASS round-4 audit regressions")


async def test_audit_round5_regressions() -> None:
    """Behavioral regression checks for all round-5 audit fixes."""
    from textual._context import active_app

    mini5 = _MiniApp()
    tok5 = active_app.set(cast(moabile.MOABile, mini5))
    try:
        # 1. _ensure_client_venv_locked handles .ready write OSError (logs, cleans vdir, returns None)
        v_fail = moabile.client_venv_dir("95.0.1")
        shutil.rmtree(v_fail, ignore_errors=True)
        orig_wt = Path.write_text
        logs5: list[str] = []

        async def _fake_venv_sh(*a: object, **_kw: object) -> tuple[int, str]:
            moabile.client_frida_bin("95.0.1").parent.mkdir(parents=True, exist_ok=True)
            moabile.client_frida_bin("95.0.1").write_text("#!/bin/sh\n")
            return 0, "ok"

        def _fail_ready_wt(self_p: Path, data: str, *a: object, **kw: object) -> int:
            if self_p.name == ".ready":
                raise OSError(28, "No space left on device")
            return orig_wt(self_p, data, *a, **kw)  # type: ignore[arg-type]

        try:
            with patch("moabile.sh", side_effect=_fake_venv_sh), \
                 patch.object(Path, "write_text", _fail_ready_wt):
                res_v5 = await moabile._ensure_client_venv_locked("95.0.1", log_fn=logs5.append)
            assert res_v5 is None and not v_fail.exists()
            assert any("No space left on device" in ln for ln in logs5), logs5
        finally:
            shutil.rmtree(v_fail, ignore_errors=True)

        # 2. _ensure_frida_locked runs frida_blocker before check_art_module on non-rooted Android
        ap5 = moabile.AndroidPanel("emu-r5", cast(moabile.MOABile, mini5))
        ap5.root = False
        with patch.object(ap5, "frida_pid", new=AsyncMock(return_value=None)), \
             patch.object(ap5, "check_art_module", new=AsyncMock(return_value=False)) as m_art5:
            assert await ap5.ensure_frida() is False
            assert not m_art5.called

        # 3. IosPanel control_path & _ssh_control_opt handle spaces, %, and long TMPDIR
        ios5 = moabile.IosPanel("ios-r5", cast(moabile.MOABile, mini5))
        ios5.ssh_host, ios5.ssh_port = "127.0.0.1", 2222
        assert ios5._ssh_control_opt("/tmp/a b/c%r") == 'ControlPath="/tmp/a b/c%%r"'
        for bad_tmp in ("/tmp/my dir r5", "/tmp/a%r_r5", "/tmp/" + "x" * 70):
            with patch("tempfile.gettempdir", return_value=bad_tmp), \
                 patch.object(ios5, "_verified_sock_dir", side_effect=lambda p: p):
                cp5 = ios5.control_path()
                assert cp5.startswith("/tmp/") and len(cp5) <= 84, (bad_tmp, cp5)
                assert any(opt == f"ControlPath={cp5}" for opt in ios5.ssh_argv("-O", "check"))
        with patch("tempfile.gettempdir", return_value="/tmp/space%r"), \
             patch.object(Path, "is_dir", return_value=False), \
             patch.object(ios5, "_verified_sock_dir", return_value=Path("/tmp/space%r")):
            argv_q = ios5.ssh_argv("-O", "check")
            assert 'ControlPath="/tmp/space%%r/' in " ".join(argv_q), argv_q

        # 4. CodeshareScreen.action_reload preserves last page & refetches when site shrinks
        cs5 = moabile.CodeshareScreen()
        cs5.site_pages, cs5.pages, cs5.page = 4, 4, 4
        cs5.browse_pages = {4: [moabile.Script("old", "", "", "")]}
        last_html = (
            '<article><h2><a href="/@u/p4/">p4</a></h2></article>'
            '<a href="?page=1">1</a><a href="?page=3">3</a>'
        )
        with patch.object(cs5, "_fetch_html", new=AsyncMock(return_value=last_html)):
            cs5.found_for = None
            cs5.browse_pages.clear()
            await cast(Any, cs5.load).__wrapped__(cs5)
        assert cs5.site_pages == 4 and cs5.pages == 4 and cs5.page == 4
        assert len(cs5.browse_pages[4]) == 1 and cs5.browse_pages[4][0].slug == "u/p4"

        cs5.site_pages, cs5.pages, cs5.page = 5, 5, 5
        cs5.browse_pages.clear()
        shrink_pages = [
            '<a href="?page=1">1</a><a href="?page=2">2</a>',
            '<article><h2><a href="/@u/p2/">p2</a></h2></article><a href="?page=1">1</a><a href="?page=2">2</a>',
        ]
        with patch.object(cs5, "_fetch_html", new=AsyncMock(side_effect=shrink_pages)):
            await cast(Any, cs5.load).__wrapped__(cs5)
        assert cs5.site_pages == 2 and cs5.pages == 2 and cs5.page == 2
        assert len(cs5.browse_pages[2]) == 1 and cs5.browse_pages[2][0].slug == "u/p2"

        # 5. AndroidPanel.cat_out handles 250-byte basename & suppresses unlink OSError in finally
        long_dest = TMP / ("a" * 246 + ".bin")
        payload_b = b"HELLO_LONG"
        orig_cat_exec = asyncio.create_subprocess_exec

        async def _fake_cat_ok(*_a: object, stdout: object = None, **_kw: object) -> object:
            cmd_str = str(_a[-1])
            m_mk = re.search(r"(__MOABILE_OK_[0-9a-f]+__)", cmd_str)
            assert m_mk is not None and stdout is not None
            sink_f = cast(Any, stdout)
            sink_f.write(payload_b + m_mk.group(1).encode())
            sink_f.flush()
            return type("Pcat", (), {
                "pid": None, "returncode": 0,
                "communicate": lambda _s: _async_val((b"", b"")),
                "wait": lambda _s: _async_val(0),
            })()

        try:
            with patch.object(ap5, "su", new=AsyncMock(return_value=(0, ""))), \
                 patch("asyncio.create_subprocess_exec", side_effect=_fake_cat_ok):
                ap5.root = True
                rc_c5, _ = await ap5.cat_out("/data/local/tmp/long", str(long_dest))
            assert rc_c5 == 0 and long_dest.read_bytes() == payload_b

            with patch.object(ap5, "su", new=AsyncMock(return_value=(0, ""))), \
                 patch("asyncio.create_subprocess_exec", side_effect=_fake_cat_ok), \
                 patch.object(Path, "replace", side_effect=OSError(28, "No space left")), \
                 patch.object(Path, "unlink", side_effect=OSError(13, "EACCES")):
                rc_err5, msg_err5 = await ap5.cat_out("/data/local/tmp/long", str(long_dest))
            assert rc_err5 == 1 and "No space left" in msg_err5
        finally:
            _ = orig_cat_exec
            long_dest.unlink(missing_ok=True)
            for leftover in TMP.glob(".moabile-pull-*.part"):
                leftover.unlink(missing_ok=True)

        # 6. push_as_root cross-fs directory rollback removes partial dest instead of nesting backup
        rb_dir = TMP / "r5_push_rb"
        rb_dir.mkdir(exist_ok=True)
        try:
            src_rb = rb_dir / "src_pkg"
            src_rb.mkdir()
            (src_rb / "new.txt").write_text("new")
            dst_rb = rb_dir / "dst_pkg"
            dst_rb.mkdir()
            (dst_rb / "old.txt").write_text("old")
            stub_bin_rb = rb_dir / "bin"
            stub_bin_rb.mkdir()
            mv_log = rb_dir / "mv_count"
            real_mv = shutil.which("mv") or "/bin/mv"
            (stub_bin_rb / "mv").write_text(
                f"#!/bin/sh\ncnt=$(wc -l < '{mv_log}' 2>/dev/null || echo 0)\n"
                f"echo x >> '{mv_log}'\n"
                f"if [ \"$cnt\" -eq 1 ]; then\n"
                f"  mkdir -p '{dst_rb}' && echo partial > '{dst_rb}/partial.txt'\n"
                f"  exit 1\n"
                f"fi\nexec '{real_mv}' \"$@\"\n",
            )
            (stub_bin_rb / "mv").chmod(0o755)
            ap5.staging_dir = str(rb_dir)
            ap5.root = True
            captured_mv: list[str] = []

            async def _copy_rb(local: str, remote: str) -> tuple[int, str]:
                shutil.copytree(local, remote)
                return 0, "ok"

            async def _run_rb(cmd: str, timeout: float = 15, **_kw: object) -> tuple[int, str]:
                captured_mv.append(cmd)
                rc_s, out_s, err_s = await asyncio.to_thread(
                    _run_sh, cmd, {**os.environ, "PATH": f"{stub_bin_rb}:/bin:/usr/bin"},
                )
                return rc_s, out_s + err_s

            with patch.object(ap5, "copy_in", side_effect=_copy_rb), \
                 patch.object(ap5, "run", side_effect=_run_rb):
                rc_rb, _ = await ap5.push_as_root(str(src_rb), str(dst_rb))
            assert rc_rb != 0
            assert (dst_rb / "old.txt").read_text() == "old"
            assert not (dst_rb / "partial.txt").exists()
            assert not list(dst_rb.glob("*.moabile-old-*"))
        finally:
            shutil.rmtree(rb_dir, ignore_errors=True)

        # 7. IosPanel: shell_argv restarts USB tunnel under master_said & avoids ssh -p 0;
        #    install uses _safe_path; launch_app guards empty package; server_files CancelledError
        ios5.master = None
        ios5.master_said = True
        ios5.ssh_host, ios5.ssh_port = "127.0.0.1", 0

        async def _tun_up_sets_port() -> bool:
            ios5.ssh_port = 2231
            return True

        with patch.object(ios5, "tunnel_up", side_effect=_tun_up_sets_port):
            sh_argv5, sh_lbl5 = await ios5.shell_argv()
        assert "-p" in sh_argv5 and "2231" in sh_argv5 and "2231" in sh_lbl5

        with patch.object(ios5, "tunnel_up", new=AsyncMock(return_value=False)):
            assert await ios5.shell_argv() == ([], "")

        ios5.ssh_host, ios5.ssh_port = "192.168.1.9", 0
        assert await ios5.shell_argv() == ([], "")
        ios5.ssh_host, ios5.ssh_port, ios5.master_said = "127.0.0.1", 2222, False

        with patch("moabile.installer_takes_commands", new=AsyncMock(return_value=True)), \
             patch("moabile.sh", new=AsyncMock(return_value=(0, "Install: Complete"))) as m_inst5:
            assert (await ios5.install("-evil.ipa"))[0] == 0
            assert m_inst5.call_args[0][-1] == "./-evil.ipa"

        ios5.package = ""
        with patch.object(ios5, "run", new=AsyncMock()) as m_lrun5:
            assert await ios5.launch_app() is False
            assert not m_lrun5.called

        with patch.object(ios5, "_fetch_arch_file", new=AsyncMock(return_value=("arm64", TMP / "fake.deb"))), \
             patch("moabile.unpack_deb", side_effect=asyncio.CancelledError()):
            shutil.rmtree(moabile.CACHE / "frida-95.5.0-iphoneos-arm64", ignore_errors=True)
            try:
                await ios5.server_files("95.5.0", "arm64")
                raise AssertionError("expected CancelledError")
            except asyncio.CancelledError:
                pass
            assert not list(moabile.CACHE.glob(".frida-95.5.0-*"))

        # 8. Real /bin/sh tests: _clear_app_plan, IosPanel.stats probe, IosPanel.pull tar quoting
        sh5_dir = TMP / "r5_ios_sh"
        sh5_dir.mkdir(exist_ok=True)
        try:
            cont_d = sh5_dir / "var" / "mobile" / "Containers" / "Data" / "Application" / "11111111-1111-1111-1111-111111111111"
            cont_d.mkdir(parents=True)
            (cont_d / ".com.apple.mobile_container_manager.metadata.plist").write_text("KEEP")
            (cont_d / ".secret_dot").write_text("WIPE")
            (cont_d / "stale.txt").write_text("WIPE")
            (sh5_dir / "bin").mkdir()
            (sh5_dir / "bin" / "chown").write_text("#!/bin/sh\nexit 0\n")
            (sh5_dir / "bin" / "chown").chmod(0o755)
            mock_c = "/var/mobile/Containers/Data/Application/11111111-1111-1111-1111-111111111111"
            _, c_real_parts, n_real = moabile.IosPanel._clear_app_plan(
                "com.r5.app", "R5Exec", "", [mock_c],
            )
            assert n_real == 1
            real_c_script = c_real_parts[0].replace(mock_c, str(cont_d))
            rc_clr, _, err_clr = await asyncio.to_thread(
                _run_sh, real_c_script, {**os.environ, "PATH": f"{sh5_dir / 'bin'}:/bin:/usr/bin"},
            )
            assert rc_clr == 0, err_clr
            assert (cont_d / ".com.apple.mobile_container_manager.metadata.plist").read_text() == "KEEP"
            assert not (cont_d / "stale.txt").exists() and not (cont_d / ".secret_dot").exists()
            assert (cont_d / "Documents").is_dir() and (cont_d / "Library" / "Preferences").is_dir()

            # IosPanel.stats() @no_ip_tool probe under empty PATH
            captured_stats_script: list[str] = []

            async def _run_stats_capture(cmd: str, **_kw: object) -> tuple[int, str]:
                captured_stats_script.append(cmd)
                probe_only = cmd[cmd.index("echo @ip;"):cmd.index("echo @ps;")]
                rc_p, out_p, _ = await asyncio.to_thread(_run_sh, probe_only, {"PATH": "/nonexistent_empty_dir"})
                assert rc_p == 0 and "@no_ip_tool" in out_p, (rc_p, out_p)
                return 0, f"@load\n0.1\n@mem\n{out_p}@ps\n"

            ios5._batt_due = 0
            ios5._no_ip_tool = False
            with patch.object(ios5, "run", side_effect=_run_stats_capture), \
                 patch.object(ios5, "wifi_address", new=AsyncMock(return_value="")):
                await ios5.stats()
            assert ios5._no_ip_tool is True and captured_stats_script

            # IosPanel.pull() tar command with '-' and spaces piped through _extract_tar_safe
            pull_src_d = sh5_dir / "pull_src"
            pull_dst_d = sh5_dir / "pull_dst"
            pull_src_d.mkdir()
            pull_dst_d.mkdir()
            weird_f = pull_src_d / "-weird name.txt"
            weird_f.write_text("TAR_WEIRD_OK")

            def _fake_pull_tar(
                argv: list[str], _feed: bytes, local: Path, _timeout: float, _holder: list[object],
            ) -> tuple[int, str]:
                remote_cmd = argv[-1].removeprefix(moabile.IOS_PATH)
                proc_tar = subprocess.run(
                    ["/bin/sh", "-c", remote_cmd], capture_output=True, check=False,
                )
                assert proc_tar.returncode == 0, proc_tar.stderr
                with tarfile.open(fileobj=io.BytesIO(proc_tar.stdout), mode="r:*") as tf:
                    moabile._extract_tar_safe(tf, local)
                return 0, ""

            with patch.object(ios5, "master_up", new=AsyncMock(return_value=True)), \
                 patch.object(ios5, "as_root", side_effect=lambda s: (moabile.IOS_PATH + s, b"")), \
                 patch("moabile._pull_tar_stream", side_effect=_fake_pull_tar):
                rc_pt, _ = await ios5.pull(str(weird_f), str(pull_dst_d))
            assert rc_pt == 0 and (pull_dst_d / "-weird name.txt").read_text() == "TAR_WEIRD_OK"
        finally:
            shutil.rmtree(sh5_dir, ignore_errors=True)

        # 9. Unmounted MOABile.on_key handles empty screen_stack without ScreenStackError
        unmounted5 = moabile.MOABile()
        unmounted5.on_key(events.Key("ctrl+c", "ctrl+c"))
        unmounted5.on_key(events.Key("escape", "escape"))

        # 10. Mounted: action_rescan sidebar DeviceName + tunnel-down reset; keep_focus_alive across modal;
        #     TerminalPane.running while fd draining; StreamPane >=2000 burst; LogPane immediate scroll
        app5 = moabile.MOABile()
        with patch.object(moabile.MOABile, "startup"):
            async with app5.run_test(size=(80, 24)) as pilot5:
                app5._ticking = True

                # action_rescan renders newly trusted DeviceName and clears tunnel-down
                ios_m5 = moabile.IosPanel("ios-trust5", app5)
                ios_m5._said.add("tunnel-down")
                ios_m5.root = False

                async def _trust_describe() -> None:
                    ios_m5.props["DeviceName"] = "TrustPhone5"

                ios_m5.describe = _trust_describe  # type: ignore[method-assign]
                ios_m5.load_packages = lambda: _async_val(None)  # type: ignore[assignment]
                await app5.screen.mount(ios_m5)
                app5.serials = [ios_m5.serial]
                app5.kinds = {ios_m5.serial: "ios"}
                app5._ticking = False
                with patch.object(app5, "refresh_devices", new=AsyncMock()):
                    await cast(Any, moabile.MOABile.action_rescan).__wrapped__(app5)
                app5._ticking = True
                await pilot5.pause()
                assert "tunnel-down" not in ios_m5._said
                dev_rows_txt = " ".join(
                    str(lbl.render()) for lbl in app5.query_one("#devices", ListView).query(Label)
                )
                assert "TrustPhone5" in dev_rows_txt, dev_rows_txt

                # TerminalPane.running stays True while proc.poll() is not None and fd is open
                tp5 = moabile.TerminalPane(ios_m5, pane_id="term-drain5")
                ios_m5._panes = [tp5]
                await ios_m5.mount(tp5)
                await pilot5.pause()
                tp5.vt = moabile._TrackingHistoryScreen(20, 4)
                tp5.stream = moabile.pyte.ByteStream(tp5.vt)
                tp5.proc = type("Exited5", (), {"pid": None, "poll": lambda s: 0, "wait": lambda s, **k: 0})()
                r5, w5 = os.pipe()
                os.close(w5)
                tp5.fd = r5
                try:
                    assert tp5.running is True
                    ios_m5.start_tool(["cat"], "cat2")
                    await pilot5.pause()
                    assert len(ios_m5._panes) == 2
                    # Drain EOF on tp5 -> closes r5 and marks running False
                    tp5._readable()
                    assert tp5.fd is None and tp5.running is False
                finally:
                    if tp5.fd is not None:
                        with contextlib.suppress(OSError):
                            os.close(tp5.fd)
                        tp5.fd = None
                    for p_clean in list(ios_m5._panes):
                        p_clean.stop()
                    await pilot5.pause()

                # StreamPane >= 2000 burst with active filter evicts stale matches before render
                sp5 = moabile.StreamPane(ios_m5, "syslog", filter_text="error", pane_id="sp-burst5")
                ios_m5._panes.append(sp5)
                await ios_m5.mount(sp5)
                await pilot5.pause()
                sp5.append_lines([f"error {i}" for i in range(50)] + [f"info {i}" for i in range(2950)])
                assert len(sp5._raw) == 2000 and sp5._shown == 0 and len(sp5.log_view.lines) == 0
                sp5.stop()
                await sp5.remove()

                # LogPane mouse wheel & edge drag update selection_end immediately
                lp5 = ios_m5.query_one(f"#log-{ios_m5.uid}", moabile.LogPane)
                for idx5 in range(60):
                    lp5.write(f"log row {idx5}")
                await pilot5.pause()
                lp5.scroll_home(animate=False, immediate=True)
                lp5.on_mouse_down(events.MouseDown(
                    lp5, x=1, y=0, delta_x=0, delta_y=0, button=1, shift=False, meta=False, ctrl=False,
                ))
                lp5.on_mouse_scroll_down(events.MouseScrollDown(
                    lp5, x=1, y=2, delta_x=0, delta_y=0, button=1, shift=False, meta=False, ctrl=False,
                ))
                assert lp5.scroll_offset.y > 0 and lp5.selection_end is not None and lp5.selection_end[1] > 0
                lp5.on_mouse_move(events.MouseMove(
                    lp5, x=1, y=999, delta_x=0, delta_y=0, button=1,
                    ctrl=False, meta=False, shift=False, screen_x=1, screen_y=999,
                ))
                lp5.on_mouse_move(events.MouseMove(
                    lp5, x=1, y=-2, delta_x=0, delta_y=0, button=1,
                    ctrl=False, meta=False, shift=False, screen_x=1, screen_y=-2,
                ))
                lp5.on_mouse_up(events.MouseUp(
                    lp5, x=1, y=0, delta_x=0, delta_y=0, button=1, shift=False, meta=False, ctrl=False,
                ))

                # Unplugging panel with focused TerminalPane while modal is open keeps base focus clean
                dp_k5 = StubPanel("kp5", app5)
                await app5.screen.mount(dp_k5)
                await pilot5.pause()
                dp_k5.start_tool(["sh", "-c", "sleep 5"], "s5")
                assert await settle(pilot5, lambda: any(isinstance(p, moabile.TerminalPane) and p.running for p in dp_k5._panes))
                tp_k5 = next(p for p in dp_k5._panes if isinstance(p, moabile.TerminalPane))
                tp_k5.focus()
                await pilot5.pause()
                assert app5.focused is tp_k5
                app5.push_screen(moabile.ConfirmScreen("q", "y", "n"))
                assert await on_screen(pilot5, app5, moabile.ConfirmScreen)
                await dp_k5.shutdown()
                await dp_k5.remove()
                app5.keep_focus_alive()
                base5 = app5._base_screen()
                assert base5 is not None and (base5.focused is None or base5.focused.is_attached)
                app5.pop_screen()
                await pilot5.pause()
                assert app5.check_action("rescan", ()) is True
                assert app5.focused is None or app5.focused.is_attached

                with patch.object(app5, "target", return_value=ios_m5), \
                     patch.object(ios_m5, "shell_argv", new=AsyncMock(return_value=([], ""))), \
                     patch.object(ios_m5, "start_tool") as m_st5:
                    await cast(Any, moabile.MOABile.action_shell).__wrapped__(app5)
                    assert not m_st5.called

                await ios_m5.shutdown()
                await ios_m5.remove()
    finally:
        active_app.reset(tok5)

    print("PASS round-5 audit regressions")


async def test_audit_round6_regressions() -> None:
    """Behavioral regression checks for all round-6 audit fixes."""
    from textual._context import active_app

    mini6 = _MiniApp()
    tok6 = active_app.set(cast(moabile.MOABile, mini6))
    try:
        # 1. IosPanel.launch_app & wake_app snapshot package against mid-await deselection/switch
        ios6 = moabile.IosPanel("ios-r6", cast(moabile.MOABile, mini6))
        ios6.ssh_user = "mobile"

        calls6: list[tuple[str, bool]] = []

        async def _deselect_on_open(cmd: str, *, root: bool = True, **_kw: object) -> tuple[int, str]:
            calls6.append((cmd, root))
            ios6.package = None
            return 1, "springboard denied"

        ios6.package = "com.r6.app"
        with patch.object(ios6, "run", side_effect=_deselect_on_open):
            assert await ios6.launch_app() is False
        assert len(calls6) == 1 and calls6[0][1] is False

        calls6.clear()

        async def _switch_on_open(cmd: str, *, root: bool = True, **_kw: object) -> tuple[int, str]:
            calls6.append((cmd, root))
            ios6.package = "com.r6.other"
            return 1, "springboard denied"

        ios6.package = "com.r6.orig"
        with patch.object(ios6, "run", side_effect=_switch_on_open):
            assert await ios6.launch_app() is False
        assert len(calls6) == 1

        wake_writes6: list[str] = []

        async def _clear_during_wake() -> bool:
            ios6.package = None
            return False

        ios6.package = "com.r6.wake"
        with patch.object(ios6, "launch_app", side_effect=_clear_during_wake), \
             patch.object(ios6, "write", side_effect=wake_writes6.append):
            await ios6.wake_app()
        assert any("open com.r6.wake on the phone" in w for w in wake_writes6), wake_writes6

        # 2. ControlPath quoting & fallback for ', ", \, and spaces; ssh -G verification
        ios6.ssh_host, ios6.ssh_port = "127.0.0.1", 2222
        quoted6 = ios6._ssh_control_opt('/tmp/a"b\\c\'d%r e')
        assert quoted6 == 'ControlPath="/tmp/a\\"b\\\\c\'d%%r e"', quoted6
        for q_tmp in ("/tmp/o'brien", "/tmp/back\\slash"):
            with patch("tempfile.gettempdir", return_value=q_tmp), \
                 patch.object(ios6, "_verified_sock_dir", side_effect=lambda p: p):
                cp_q = ios6.control_path()
                assert cp_q.startswith("/tmp/moabile-"), cp_q
        real_ssh = "/usr/bin/ssh"
        if os.access(real_ssh, os.X_OK):
            res_ssh = await asyncio.to_thread(
                subprocess.run,
                [real_ssh, "-G", "-o", quoted6, "127.0.0.1"],
                capture_output=True, text=True, check=False,
            )
            assert res_ssh.returncode == 0, res_ssh.stderr

        # 3. ssh_argv ControlMaster=no for master (-M -> true) & interactive shell (-> false), scp
        master_argv6 = ios6.ssh_argv("-M", "-N", batch=False)
        assert "ControlMaster=no" in master_argv6 and "ControlMaster=yes" not in master_argv6
        shell_opts6 = ios6.ssh_argv(batch=False)
        assert "ControlMaster=no" in shell_opts6 and "ControlMaster=auto" not in shell_opts6
        if os.access(real_ssh, os.X_OK):
            with patch.object(ios6, "_verified_sock_dir", side_effect=lambda p: p):
                m_g = await asyncio.to_thread(
                    subprocess.run,
                    [real_ssh, "-G", "-F", "/dev/null", *ios6.ssh_argv("-M", "-N", batch=False)[1:]],
                    capture_output=True, text=True, check=False,
                )
                s_g = await asyncio.to_thread(
                    subprocess.run,
                    [real_ssh, "-G", "-F", "/dev/null", *ios6.ssh_argv(batch=False)[1:]],
                    capture_output=True, text=True, check=False,
                )
            assert m_g.returncode == 0 and "controlmaster true" in m_g.stdout.lower(), m_g.stdout
            assert s_g.returncode == 0 and "controlmaster false" in s_g.stdout.lower(), s_g.stdout
        with patch.object(ios6, "master_up", new=AsyncMock(return_value=True)), \
             patch.object(ios6, "_verified_sock_dir", side_effect=lambda p: p), \
             patch("moabile.sh", new=AsyncMock(return_value=(0, "ok"))) as m_scp6:
            await ios6.copy_in("/tmp/l", "/tmp/r")
            assert "ControlMaster=no" in m_scp6.call_args[0]

        # 4. IosPanel.can_stage requires root; DevicePanel.push mkdir uses root=False;
        #    push_as_root cleanup tries root=False first and falls back to root=True
        ios6.ssh_user, ios6.root = "mobile", False
        assert ios6.can_stage is False
        ios6.root = True
        assert ios6.can_stage is True

        ios6.root = False
        push_runs6: list[tuple[str, bool]] = []

        async def _rec_push_run(cmd: str, *, root: bool = True, **_kw: object) -> tuple[int, str]:
            push_runs6.append((cmd, root))
            return 0, ""

        with patch.object(ios6, "copy_in", new=AsyncMock(side_effect=[
            (1, "No such file or directory"), (0, "ok"),
        ])), patch.object(ios6, "run", side_effect=_rec_push_run):
            rc_p6, _ = await ios6.push("/tmp/f", "/var/mobile/newdir/f")
        assert rc_p6 == 0 and push_runs6 == [("mkdir -p -- /var/mobile/newdir", False)]

        ap6 = moabile.AndroidPanel("emu-r6", cast(moabile.MOABile, mini6))
        ap6.root = True
        rm_calls_ok: list[tuple[str, bool]] = []

        async def _fail_move_rm_user_ok(
            cmd: str, *, timeout: float = 15, root: bool = True,
        ) -> tuple[int, str]:
            if cmd.startswith("rm -rf"):
                rm_calls_ok.append((cmd, root))
                return 0, ""
            if "mv --" in cmd:
                return 1, "denied"
            return 0, ""

        f6 = TMP / "r6_stage.txt"
        f6.write_text("hi")
        try:
            with patch.object(ap6, "copy_in", new=AsyncMock(return_value=(0, "ok"))), \
                 patch.object(ap6, "run", side_effect=_fail_move_rm_user_ok):
                await ap6.push_as_root(str(f6), "/data/local/dest")
            assert len(rm_calls_ok) == 1 and rm_calls_ok[0][1] is False

            rm_calls_fb: list[tuple[str, bool]] = []

            async def _fail_move_rm_fallback(
                cmd: str, *, timeout: float = 15, root: bool = True,
            ) -> tuple[int, str]:
                if cmd.startswith("rm -rf"):
                    rm_calls_fb.append((cmd, root))
                    return (1, "eperm") if not root else (0, "")
                if "mv --" in cmd:
                    return 1, "denied"
                return 0, ""

            with patch.object(ap6, "copy_in", new=AsyncMock(return_value=(0, "ok"))), \
                 patch.object(ap6, "run", side_effect=_fail_move_rm_fallback):
                await ap6.push_as_root(str(f6), "/data/local/dest")
            assert [r for _, r in rm_calls_fb] == [False, True], rm_calls_fb
        finally:
            f6.unlink(missing_ok=True)

        # 5. Unmounted _update_barkey_visibility returns cleanly when base is None
        moabile.MOABile()._update_barkey_visibility()

        # 6. Mounted MOABile: idle TerminalPane hidden/unblocked, AskScreen & last-panel barkey restore,
        #    action_frida_client / action_objection stale-package guards
        with patch.object(moabile.MOABile, "startup"):
            app6 = moabile.MOABile()
            async with app6.run_test(size=(80, 24)) as pilot6:
                dp6 = StubPanel("r6-ui", app6)
                await app6.screen.mount(dp6)
                await pilot6.pause()

                tp_idle6 = next(p for p in dp6._panes if isinstance(p, moabile.TerminalPane))
                assert str(tp_idle6.styles.display) == "none"
                with patch.object(app6, "_focused_widget", return_value=tp_idle6):
                    assert app6.check_action("rescan", ()) is True

                base6 = app6._base_screen()
                assert base6 is not None
                assert base6.query_one("#barkey-b", moabile.BarKey).display is True

                ask6 = moabile.AskScreen("prompt", "", "")
                app6.push_screen(ask6)
                assert await on_screen(pilot6, app6, moabile.AskScreen)
                app6._update_barkey_visibility()
                assert base6.query_one("#barkey-b", moabile.BarKey).display is True
                app6.pop_screen()
                await pilot6.pause()
                assert base6.query_one("#barkey-b", moabile.BarKey).display is True

                # Running TerminalPane focused hides barkeys; removing last panel restores them
                dp6.start_tool(["sh", "-c", "sleep 5"], "s6")
                assert await settle(pilot6, lambda: tp_idle6.running and tp_idle6.is_attached)
                tp_idle6.focus()
                await pilot6.pause()
                assert base6.query_one("#barkey-b", moabile.BarKey).display is False
                await dp6.shutdown()
                await dp6.remove()
                app6.keep_focus_alive()
                assert base6.query_one("#barkey-b", moabile.BarKey).display is True
                assert base6.query_one("#barkey-h", moabile.BarKey).display is True

                # action_frida_client & action_objection bail when app changes/detaches mid-await
                dp6b = StubPanel("r6-guard", app6)
                await app6.screen.mount(dp6b)
                await pilot6.pause()

                async def _swap_pkg_wake() -> None:
                    dp6b.package = "com.r6.two"

                dp6b.package = "com.r6.one"
                dp6b.ensure_frida = AsyncMock(return_value=True)  # type: ignore[method-assign]
                dp6b.wake_app = _swap_pkg_wake  # type: ignore[method-assign]
                dp6b.get_frida_cmd = AsyncMock(return_value="frida")  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])), \
                     patch.object(app6, "push_screen_wait", new=AsyncMock(return_value=True)), \
                     patch.object(dp6b, "app_pid", new=AsyncMock(return_value="99")):
                    await cast(Any, moabile.MOABile.action_frida_client).__wrapped__(app6)
                assert not dp6b.get_frida_cmd.called

                async def _clear_pkg_pid() -> str | None:
                    dp6b.package = None
                    return None

                dp6b.package = "com.r6.one"
                dp6b.app_pid = _clear_pkg_pid  # type: ignore[method-assign]
                dp6b.launch_app = AsyncMock(return_value=False)  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])):
                    await cast(Any, moabile.MOABile.action_objection).__wrapped__(app6)
                assert not dp6b.launch_app.called

                # Bail in launch poll loop (8388) and after wake_app (8399) in action_objection
                async def _swap_on_launch() -> bool:
                    dp6b.package = None
                    return True

                dp6b.package = "com.r6.one"
                dp6b.app_pid = AsyncMock(return_value=None)  # type: ignore[method-assign]
                dp6b.launch_app = _swap_on_launch  # type: ignore[method-assign]
                dp6b.get_objection_cmd = AsyncMock(return_value="objection")  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])):
                    await cast(Any, moabile.MOABile.action_objection).__wrapped__(app6)
                assert not dp6b.get_objection_cmd.called

                async def _swap_on_obj_wake() -> None:
                    dp6b.package = None

                dp6b.package = "com.r6.one"
                dp6b.app_pid = AsyncMock(return_value="77")  # type: ignore[method-assign]
                dp6b.wake_app = _swap_on_obj_wake  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])):
                    await cast(Any, moabile.MOABile.action_objection).__wrapped__(app6)
                assert not dp6b.get_objection_cmd.called

                # action_objection: bail after launch_app->False, in wait loop sleep, and in else:
                async def _fail_launch_and_clear() -> bool:
                    dp6b.package = None
                    return False

                dp6b.package = "com.r6.one"
                dp6b.app_pid = AsyncMock(return_value=None)  # type: ignore[method-assign]
                dp6b.launch_app = _fail_launch_and_clear  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])), \
                     patch.object(dp6b, "fail") as m_fail_launch:
                    await cast(Any, moabile.MOABile.action_objection).__wrapped__(app6)
                    assert not m_fail_launch.called

                async def _sleep_clears(_sec: float) -> None:
                    dp6b.package = None

                dp6b.package = "com.r6.one"
                dp6b.launch_app = AsyncMock(return_value=True)  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])), \
                     patch("asyncio.sleep", side_effect=_sleep_clears), \
                     patch.object(dp6b, "fail") as m_fail_sleep:
                    await cast(Any, moabile.MOABile.action_objection).__wrapped__(app6)
                    assert not m_fail_sleep.called

                pid_calls6 = 0

                async def _pid_20_clears() -> str | None:
                    nonlocal pid_calls6
                    pid_calls6 += 1
                    if pid_calls6 >= 21:
                        dp6b.package = None
                    return None

                dp6b.package = "com.r6.one"
                dp6b.app_pid = _pid_20_clears  # type: ignore[method-assign]
                with patch.object(app6, "target", return_value=dp6b), \
                     patch.object(app6, "_prompt_tool_args", new=AsyncMock(return_value=[])), \
                     patch("asyncio.sleep", new=AsyncMock()), \
                     patch.object(dp6b, "fail") as m_fail_else:
                    await cast(Any, moabile.MOABile.action_objection).__wrapped__(app6)
                    assert not m_fail_else.called

                # _mirror_worker: detach during mirror_ready skips false fail toast
                async def _detach_on_mirror_ready() -> tuple[bool, str]:
                    dp6b._shutting_down = True
                    return False, "server tweak not found"

                dp6b.mirror_ready = _detach_on_mirror_ready  # type: ignore[method-assign]
                with patch.object(dp6b, "fail") as m_mir_fail:
                    await app6._mirror_worker(dp6b)
                    assert not m_mir_fail.called
                dp6b._shutting_down = False

                await dp6b.shutdown()
                await dp6b.remove()
    finally:
        active_app.reset(tok6)

    print("PASS round-6 audit regressions")


async def test_audit_round8_regressions() -> None:
    """Behavioral regression checks for round-8 through round-12 audit fixes."""
    with patch.object(moabile.MOABile, "startup"):
        app8 = moabile.MOABile()
        async with app8.run_test(size=(80, 24)) as pilot8:
            dp8 = StubPanel("r8-frida", app8)
            await app8.screen.mount(dp8)
            await pilot8.pause()

            # Round-8: Frida lifecycle & launch_server detach guards
            try:
                # toggle_frida: detach under lock before frida_pid
                dp8._shutting_down = True
                with patch.object(dp8, "frida_pid", new=AsyncMock(return_value="123")) as m_r8_pid:
                    await dp8.toggle_frida()
                    assert not m_r8_pid.called
                dp8._shutting_down = False

                # toggle_frida: detach during initial frida_pid skips kill_frida
                async def _pid_detaches() -> str | None:
                    dp8._shutting_down = True
                    return "321"

                with patch.object(dp8, "frida_pid", side_effect=_pid_detaches), \
                     patch.object(dp8, "run", new=AsyncMock()) as m_r8_run:
                    await dp8.toggle_frida()
                    assert not m_r8_run.called
                dp8._shutting_down = False

                # toggle_frida: detach during post-kill frida_pid skips fail/refresh_stats
                toggle_pids = 0

                async def _pid_detaches_second() -> str | None:
                    nonlocal toggle_pids
                    toggle_pids += 1
                    if toggle_pids == 2:
                        dp8._shutting_down = True
                    return "321"

                with patch.object(dp8, "frida_pid", side_effect=_pid_detaches_second), \
                     patch.object(dp8, "run", new=AsyncMock(return_value=(0, ""))), \
                     patch("asyncio.sleep", new=AsyncMock()), \
                     patch.object(dp8, "fail") as m_r8_fail, \
                     patch.object(dp8, "refresh_stats", new=AsyncMock()) as m_r8_stats:
                    await dp8.toggle_frida()
                    assert not m_r8_fail.called
                    assert not m_r8_stats.called
                dp8._shutting_down = False

                # purge_frida: detach while waiting for _frida_lock skips do_purge
                prompted = asyncio.Event()

                async def _prompt_s(_scr: object) -> str:
                    prompted.set()
                    return "s"

                with patch.object(app8, "push_screen_wait", side_effect=_prompt_s), \
                     patch.object(dp8, "do_purge", new=AsyncMock()) as m_r8_purge:
                    async with dp8._frida_lock:
                        purge_task = asyncio.create_task(dp8.purge_frida())
                        await prompted.wait()
                        dp8._shutting_down = True
                    await purge_task
                    assert not m_r8_purge.called
                dp8._shutting_down = False

                # _choose_frida_version: detach during server_bytes skips modal
                async def _sb_detaches() -> int:
                    dp8._shutting_down = True
                    return 2048

                with patch.object(dp8, "server_bytes", side_effect=_sb_detaches), \
                     patch.object(app8, "push_screen_wait", new=AsyncMock()) as m_r8_push:
                    assert await dp8._choose_frida_version("16.5.9", "arm64") is None
                    assert not m_r8_push.called
                dp8._shutting_down = False

                # _ensure_frida_locked: detach after frida_pid
                async def _ep_pid_detaches() -> str | None:
                    dp8._shutting_down = True
                    return None

                with patch.object(dp8, "frida_pid", side_effect=_ep_pid_detaches), \
                     patch.object(dp8, "frida_blocker", new=AsyncMock()) as m_r8_blk:
                    assert await dp8._ensure_frida_locked() is False
                    assert not m_r8_blk.called
                dp8._shutting_down = False

                # _ensure_frida_locked: detach after frida_blocker skips fail & check_art_module
                async def _blk_detaches() -> str:
                    dp8._shutting_down = True
                    return "blocked"

                with patch.object(dp8, "frida_pid", new=AsyncMock(return_value=None)), \
                     patch.object(dp8, "frida_blocker", side_effect=_blk_detaches), \
                     patch.object(dp8, "fail") as m_r8_efail, \
                     patch.object(dp8, "check_art_module", new=AsyncMock()) as m_r8_art:
                    assert await dp8._ensure_frida_locked() is False
                    assert not m_r8_efail.called
                    assert not m_r8_art.called
                dp8._shutting_down = False

                # _ensure_frida_locked: detach after _local_frida_version skips chooser
                async def _local_detaches() -> tuple[str, str]:
                    dp8._shutting_down = True
                    return "16.5.9", "16.5.9"

                with patch.object(dp8, "frida_pid", new=AsyncMock(return_value=None)), \
                     patch.object(dp8, "frida_blocker", new=AsyncMock(return_value=None)), \
                     patch.object(dp8, "check_art_module", new=AsyncMock(return_value=True)), \
                     patch.object(dp8, "_local_frida_version", side_effect=_local_detaches), \
                     patch.object(dp8, "_choose_frida_version", new=AsyncMock()) as m_r8_ch:
                    assert await dp8._ensure_frida_locked() is False
                    assert not m_r8_ch.called
                dp8._shutting_down = False

                # check_art_module: detach after detect_art_update skips modal
                mini_r8 = type("_MiniR8", (), {"is_running": False, "push_screen_wait": AsyncMock()})()
                ap_r8 = moabile.AndroidPanel("r8-and", cast(moabile.MOABile, mini_r8))

                async def _art_detaches() -> bool:
                    ap_r8._shutting_down = True
                    return True

                ap_r8._art_warned = False
                with patch.object(ap_r8, "detect_art_update", side_effect=_art_detaches):
                    assert await ap_r8.check_art_module() is False
                    assert not mini_r8.push_screen_wait.called

                # launch_server: detach during sleep loop, during frida_pid, and during cat log_path
                async def _sleep_detaches(_sec: float) -> None:
                    dp8._shutting_down = True

                with patch.object(dp8, "run", new=AsyncMock(return_value=(0, ""))), \
                     patch("asyncio.sleep", side_effect=_sleep_detaches), \
                     patch.object(dp8, "frida_pid", new=AsyncMock(return_value=None)) as m_r8_lpid:
                    assert await dp8.launch_server("srv") is False
                    assert m_r8_lpid.await_count == 1
                dp8._shutting_down = False

                lpid_calls = 0

                async def _lpid_detaches() -> str | None:
                    nonlocal lpid_calls
                    lpid_calls += 1
                    if lpid_calls == 2:
                        dp8._shutting_down = True
                        return "999"
                    return None

                with patch.object(dp8, "run", new=AsyncMock(return_value=(0, ""))), \
                     patch("asyncio.sleep", new=AsyncMock()), \
                     patch.object(dp8, "frida_pid", side_effect=_lpid_detaches), \
                     patch.object(dp8, "fail") as m_r8_lfail, \
                     patch.object(dp8, "refresh_stats", new=AsyncMock()) as m_r8_lstats:
                    assert await dp8.launch_server("srv") is False
                    assert not m_r8_lfail.called
                    assert not m_r8_lstats.called
                dp8._shutting_down = False

                async def _cat_detaches(cmd: str) -> tuple[int, str]:
                    if "cat " in cmd:
                        dp8._shutting_down = True
                        return 0, "boom"
                    return 0, ""

                with patch.object(dp8, "run", side_effect=_cat_detaches), \
                     patch("asyncio.sleep", new=AsyncMock()), \
                     patch.object(dp8, "frida_pid", new=AsyncMock(return_value=None)), \
                     patch.object(dp8, "fail") as m_r8_cfail:
                    assert await dp8.launch_server("srv") is False
                    assert not m_r8_cfail.called
            finally:
                dp8._shutting_down = False

            # Round-9: purge_all_client_venvs & purge_frida re-check live versions after await
            cc9 = TMP / "r9_clients"
            cc9b = TMP / "r9_clients_inlock"
            try:
                v9a = cc9 / "frida-15.1.0"
                v9b = cc9 / "frida-16.5.9"
                v9a.mkdir(parents=True, exist_ok=True)
                v9b.mkdir(parents=True, exist_ok=True)
                live9: set[str] = set()
                orig_rmtree9 = shutil.rmtree

                def _rmtree_activates_other(
                    path: str | Path, *a: Any, **kw: Any
                ) -> None:
                    p9 = Path(path)
                    if p9 == v9a:
                        live9.add("16.5.9")
                    elif p9 == v9b:
                        live9.add("15.1.0")
                    orig_rmtree9(path, *a, **kw)

                with patch.object(moabile, "CLIENTS_CACHE", cc9), \
                     patch("shutil.rmtree", side_effect=_rmtree_activates_other):
                    removed9 = await moabile.purge_all_client_venvs(lambda: live9)
                    assert removed9 == 1
                    assert v9a.exists() != v9b.exists()
                    survivor = "15.1.0" if v9a.exists() else "16.5.9"
                    assert survivor in live9

                v9c = cc9b / "frida-17.0.0"
                v9c.mkdir(parents=True, exist_ok=True)
                skip_calls9 = 0

                def _skip_inside_lock() -> set[str]:
                    nonlocal skip_calls9
                    skip_calls9 += 1
                    return set() if skip_calls9 == 1 else {"17.0.0"}

                with patch.object(moabile, "CLIENTS_CACHE", cc9b):
                    assert await moabile.purge_all_client_venvs(_skip_inside_lock) == 0
                    assert v9c.is_dir()

                seen_prune9: list[tuple[str, set[str]]] = []

                async def _purge_venvs_restarts(
                    skip_arg: object = (),
                ) -> int:
                    assert callable(skip_arg)
                    assert skip_arg() == set()
                    dp8.frida_version = "16.8.1"
                    assert "16.8.1" in skip_arg()
                    return 1

                async def _record_prune9(ver: str, keep_extra: object = ()) -> None:
                    assert callable(keep_extra)
                    seen_prune9.append((ver, set(keep_extra())))

                with patch.object(app8, "push_screen_wait", new=AsyncMock(return_value="a")), \
                     patch.object(dp8, "do_purge", new=AsyncMock(return_value=True)), \
                     patch("moabile.purge_all_client_venvs", side_effect=_purge_venvs_restarts), \
                     patch.object(dp8, "prune_cache", side_effect=_record_prune9):
                    await dp8.purge_frida()
                    assert seen_prune9 == [("", {"16.8.1"})]
            finally:
                dp8.frida_version = None
                shutil.rmtree(cc9, ignore_errors=True)
                shutil.rmtree(cc9b, ignore_errors=True)

            # Round-10: MOABile.action_frida_purge live extras & async prune_cache lock/race guards
            cc10 = TMP / "r10_clients"
            cache10 = TMP / "r10_cache"
            cache10b = TMP / "r10_cache_b"
            cache10c = TMP / "r10_cache_c"
            p_locked = cache10 / "frida-server-14.0.0-android-arm64"
            p10a = cache10b / "frida-server-14.1.0-android-arm64"
            p10b = cache10b / "frida-server-14.2.0-android-arm64"
            p10c = cache10c / "frida-server-14.3.0-android-arm64"
            try:
                (cc10 / "frida-15.0.0").mkdir(parents=True, exist_ok=True)
                seen_prune10: list[tuple[str, set[str]]] = []

                async def _purge10_activates(skip_arg: object = ()) -> int:
                    assert callable(skip_arg)
                    dp8.frida_version = "16.9.1"
                    assert "16.9.1" in skip_arg()
                    return 1

                async def _record_prune10(ver: str, keep_extra: object = ()) -> None:
                    assert callable(keep_extra)
                    seen_prune10.append((ver, set(keep_extra())))

                with patch.object(moabile, "CLIENTS_CACHE", cc10), \
                     patch.object(moabile.MOABile, "active", new_callable=PropertyMock, return_value=None), \
                     patch.object(app8, "push_screen_wait", new=AsyncMock(return_value=True)), \
                     patch("moabile.purge_all_client_venvs", side_effect=_purge10_activates), \
                     patch.object(moabile.DevicePanel, "prune_cache", side_effect=_record_prune10):
                    await cast(Any, moabile.MOABile.action_frida_purge).__wrapped__(app8)
                    assert seen_prune10 == [("", {"16.9.1"})]
                dp8.frida_version = None

                cache10.mkdir(parents=True, exist_ok=True)
                p_locked.write_bytes(b"x")
                lock10 = moabile._DOWNLOAD_LOCKS.setdefault(p_locked, asyncio.Lock())
                async with lock10:
                    with patch.object(moabile, "CACHE", cache10), \
                         patch.object(moabile, "CLIENTS_CACHE", cache10 / "clients"):
                        await moabile.DevicePanel.prune_cache("16.5.9")
                        assert p_locked.exists()

                cache10b.mkdir(parents=True, exist_ok=True)
                p10a.write_bytes(b"x")
                p10b.write_bytes(b"x")
                live10: set[str] = set()
                orig_unlink10 = Path.unlink

                def _unlink_activates(self_p: Path, missing_ok: bool = False) -> None:
                    if self_p == p10a:
                        live10.add("14.2.0")
                    elif self_p == p10b:
                        live10.add("14.1.0")
                    orig_unlink10(self_p, missing_ok=missing_ok)

                with patch.object(moabile, "CACHE", cache10b), \
                     patch.object(moabile, "CLIENTS_CACHE", cache10b / "clients"), \
                     patch.object(Path, "unlink", _unlink_activates):
                    await moabile.DevicePanel.prune_cache("", lambda: live10)
                    assert p10a.exists() != p10b.exists()
                    assert ("14.1.0" if p10a.exists() else "14.2.0") in live10

                cache10c.mkdir(parents=True, exist_ok=True)
                p10c.write_bytes(b"x")
                keep_calls10 = 0

                def _keep_in_lock10() -> set[str]:
                    nonlocal keep_calls10
                    keep_calls10 += 1
                    return set() if keep_calls10 == 1 else {"14.3.0"}

                with patch.object(moabile, "CACHE", cache10c), \
                     patch.object(moabile, "CLIENTS_CACHE", cache10c / "clients"):
                    await moabile.DevicePanel.prune_cache("", _keep_in_lock10)
                    assert p10c.exists()
                    assert keep_calls10 >= 2
            finally:
                dp8.frida_version = None
                for lp in (p_locked, p10a, p10b, p10c):
                    moabile._DOWNLOAD_LOCKS.pop(lp, None)
                for td in (cc10, cache10, cache10b, cache10c):
                    shutil.rmtree(td, ignore_errors=True)

            # Round-12: prune_cache symlink/non-frida/O(1)-keep guards & weak lock maps
            cache12 = TMP / "r12_cache"
            cc12 = TMP / "r12_clients"
            sym_target12 = TMP / "r12_sym_target"
            cache12_once = TMP / "r12_cache_once"
            real_cli12 = TMP / "r12_real_cli"
            try:
                cache12.mkdir(parents=True, exist_ok=True)
                cc12.mkdir(parents=True, exist_ok=True)
                sym_target12.mkdir(parents=True, exist_ok=True)
                (sym_target12 / "keep.txt").write_text("safe")
                (cc12 / "android").mkdir(exist_ok=True)
                real_cli12.mkdir(exist_ok=True)
                (cc12 / "frida-13.0.0").symlink_to(real_cli12)
                p_stray12 = cache12 / "frida-server-13.0.0-android-arm64"
                p_stray12.write_bytes(b"x")
                p_sym12 = cache12 / "stale-dir-link"
                p_sym12.symlink_to(sym_target12)

                with patch.object(moabile, "CACHE", cache12), \
                     patch.object(moabile, "CLIENTS_CACHE", cc12):
                    await moabile.DevicePanel.prune_cache("16.5.9")
                assert not p_stray12.exists()
                assert not p_sym12.exists() and not p_sym12.is_symlink()
                assert (sym_target12 / "keep.txt").read_text() == "safe"
                gc.collect()
                assert p_stray12 not in moabile._DOWNLOAD_LOCKS

                def _touch_cl12() -> None:
                    _ = moabile._CLIENT_LOCKS.setdefault("r12-gc", asyncio.Lock())

                _touch_cl12()
                gc.collect()
                assert "r12-gc" not in moabile._CLIENT_LOCKS

                cache12_once.mkdir(parents=True, exist_ok=True)
                for idx12 in range(5):
                    (cache12_once / f"frida-server-16.5.{idx12}-android-arm64").write_bytes(b"k")
                keep_count12 = 0

                def _count_keep12() -> set[str]:
                    nonlocal keep_count12
                    keep_count12 += 1
                    return {f"16.5.{i}" for i in range(5)}

                with patch.object(moabile, "CACHE", cache12_once), \
                     patch.object(moabile, "CLIENTS_CACHE", cache12_once / "clients"):
                    await moabile.DevicePanel.prune_cache("", _count_keep12)
                assert keep_count12 == 1
            finally:
                for td in (cache12, cc12, sym_target12, real_cli12, cache12_once):
                    shutil.rmtree(td, ignore_errors=True)

            await dp8.shutdown()
            await dp8.remove()

    print("PASS round-8+ audit regressions")


async def test_stress() -> None:
    """Hammer the bindings in a random order while the status poll runs.

    Toggles that race each other are how half the bugs in this file were found:
    a pane started twice, a view stopped mid-frame, a panel closed under a poll.

    With an app selected, and with y, n and escape in the pool: half the keys
    put a question up first — which of the two logs, whether to attach or
    spawn, whether to take frida-server off the device — and a run that never
    answers one spends the rest of itself inside a modal, hammering nothing.
    """
    random.seed(11)
    app = moabile.MOABile()
    async with app.run_test() as pilot:
        assert await on_screen(pilot, app, moabile.DepsScreen)
        await pilot.press("enter")
        assert await settle(pilot, lambda: bool(app.panels), tries=200)
        devices = app.query_one("#devices", ListView)
        packages = app.query_one("#packages", ListView)
        # An app selected: most of what these keys reach — the log filter, the
        # attach question, the pid in the stats line — needs one.
        assert await settle(pilot, lambda: len(packages._nodes) > 1, tries=200), \
            len(packages._nodes)
        select(packages, "com.target.app")
        assert await settle(pilot, lambda: any(p.package for p in app.panels), tries=200), \
            [p.package for p in app.panels]
        # And as if the app were up: the attach question, the log's pid filter
        # and the pid in the stats line all hang off there being a pid to find,
        # so without this the keys walk straight past the half of the code that
        # only runs when an app is running.
        running = [TMP / f"running-{serial}"
                   for serial in ("emulator-5554", "emulator-5556")]
        for flag in running:
            flag.touch()
        # Every key the bar has, less two: q asks to quit and would end the
        # run, and v writes an svg wherever the process happens to be standing.
        # The rest open modals over each other on purpose — y, n and escape are
        # in the pool so they get answered rather than piling up.
        keys = [b.key for b in moabile.MOABile.BINDINGS
                if isinstance(b, moabile.Binding) and b.key not in ("q", "v")]
        keys += ["y", "n", "escape"]
        try:
            for i in range(200):
                await pilot.press(random.choice(keys))
                if i % 17 == 0 and devices._nodes:
                    devices.index = random.randrange(len(devices._nodes))
                    devices.action_select_cursor()
                if i % 5 == 0:
                    await pilot.pause(0.02)
        finally:
            for flag in running:                 # the phases below start it themselves
                flag.unlink(missing_ok=True)
        await pilot.pause(0.5)
        for panel in app.panels:
            await panel.shutdown()
    # run_test re-raises anything a worker threw, so reaching here is the result.
    print("PASS 200 random actions in a row leave the app standing")


async def test_gate() -> None:
    """A missing tool has to be installed before the app will let anyone in."""
    app = moabile.MOABile()
    async with app.run_test() as pilot:
        assert await on_screen(pilot, app, moabile.DepsScreen)
        screen = cast(moabile.DepsScreen, app.screen)
        # Neither family complete: android is a scrcpy short, ios an ioscpy.
        assert [t.name for t in screen.missing] == ["scrcpy", "ioscpy"], screen.missing
        assert screen.blocked and screen.ready == [], screen.ready
        # No install commands in the hints: the package manager and the package
        # name are the host's business and both drift, so a row names the project.
        assert not [t for t in screen.tools
                    if any(w in t.source for w in ("install", "apt", "brew", "dnf",
                                                   "pacman", "pipx", "pkg"))], \
            [t.source for t in screen.tools]
        assert all(t.why for t in screen.tools), "a tool that does not say what it is for"
        await pilot.press("enter")
        # The gate re-checks and pushes a fresh screen, so wait for that rather
        # than for a fixed delay.
        assert await on_screen(pilot, app, moabile.DepsScreen), app.screen
        screen = cast(moabile.DepsScreen, app.screen)
        assert screen.blocked, "enter got past the gate"
        assert not app.panels, "the app started with no usable family"

        # Answers --version at once, otherwise stays up like the real window.
        fake("scrcpy", '[[ "$*" == "--version" ]] && { echo "scrcpy 2.4"; exit 0; }\nsleep 40')
        await pilot.press("r")
        # One complete family is enough to get in, even with the other short.
        assert await settle(pilot, lambda: not cast(moabile.DepsScreen, app.screen).blocked), "recheck did not clear it"
        screen = cast(moabile.DepsScreen, app.screen)
        assert screen.ready == ["android"], screen.ready
        assert [t.name for t in screen.missing] == ["ioscpy"], screen.missing
        fake("ioscpy", '[[ "$*" == "--version" ]] && { echo "ioscpy 1.0.3"; exit 0; }\nsleep 40')
        await pilot.press("r")
        assert await settle(pilot, lambda: not cast(moabile.DepsScreen, app.screen).missing), "recheck did not clear it"
        screen = cast(moabile.DepsScreen, app.screen)
        # Just the number: "scrcpy 2.4" and "Android Debug Bridge version
        # 1.0.41" both say the name, which the row already has.
        found = {t.name: t.version for t in screen.tools}
        assert found["scrcpy"] == "2.4" and found["adb"] == "1.0.41", found
        assert all(re.fullmatch(r"[\d.]+", v) for v in found.values()), found
        assert found["objection"] == "1.11.0" and found["curl"] == "8.5.0", found
        await pilot.press("enter")
        assert await settle(pilot, lambda: bool(app.panels)), "gate did not open once satisfied"
        assert app.ready == ["android", "ios"], app.ready
    print("PASS startup gate blocks until a whole device family is installed")


async def phase_devices(app, pilot) -> None:
    """panels, the sidebar, and per-panel selection."""
    a, b = app.panels
    assert (a.serial, b.serial) == ("emulator-5554", "emulator-5556")
    # The model carries "[/]": unescaped, that markup crashes Static.update
    # and takes the panel with it, the way logcat lines once did.
    assert a.props["ro.product.model"] == "Pixel 4 [/] [bold]", a.props["ro.product.model"]
    # The model carries "[/]": the border renders markup, so it has to arrive
    # escaped or a device name would take the panel down.
    assert "Pixel 4" in a.border_title and "\\[/]" in a.border_title, a.border_title
    # The codename beside the model: it is what the shell prompt says too.
    assert a.border_title.endswith("· emu64x"), a.border_title
    assert "android 13 · api 33" in a.border_subtitle, a.border_subtitle
    # The unrooted device says so in its own border, the rooted one does not.
    assert "no root" in a.border_subtitle and "no root" not in b.border_subtitle, \
        (a.border_subtitle, b.border_subtitle)
    assert a.root is False and b.root is True, (a.root, b.root)
    print("PASS a panel opens per device; props and root read per device")

    side = app.query_one("#side")
    await pilot.press("b")
    await pilot.pause()
    assert side.display is False, "b did not hide the sidebar"
    await pilot.press("b")
    await pilot.pause()
    assert side.display is True, "b did not bring the sidebar back"
    print("PASS b hides and restores the sidebar")

    # The apps of the active device live at the foot of the sidebar, clear of
    # the device rows: stacked flush under them the second list read as more
    # of the first.
    devices, apps = app.query_one("#devices"), app.query_one("#apps")
    assert apps.region.bottom == side.region.bottom, (apps.region, side.region)
    assert apps.region.y > devices.region.bottom, (apps.region, devices.region)
    # The filter is a field, so it has to have a ground of its own. $boost —
    # what this used to ask for — is transparent in any theme that names its
    # own panel colour, which both of these do, so the field was a stray line
    # of text on the sidebar's own background.
    field = app.query_one("#filter", Input)
    assert field.background_colors[1] != side.background_colors[1], \
        (field.background_colors[1].hex, side.background_colors[1].hex)
    print("PASS the app list sits at the foot of the sidebar, not under the devices")

    def active_rows() -> list[str]:
        return [row.value for row in app.query_one("#devices", ListView).query(moabile.ValueItem)
                if row.has_class("-active")]

    # Two panels are open and only one of them is listening: the row for it
    # says which, and moving between panels moves the mark.
    a.focus()
    await pilot.pause()
    assert active_rows() == [a.serial], active_rows()
    b.focus()
    await pilot.pause()
    assert active_rows() == [b.serial], active_rows()
    # And the mark is one that can be seen: the row is the accent colour and
    # bold where every other row is the plain foreground. A class whose rule
    # paints nothing is exactly the trap $boost was.
    rows = list(app.query_one("#devices", ListView).query(moabile.ValueItem))
    marked = next(r for r in rows if r.has_class("-active"))
    plain = next(r for r in rows if not r.has_class("-active"))
    here = app.screen.get_style_at(3, marked.region.y)
    there = app.screen.get_style_at(3, plain.region.y)
    assert here.bold and here.color != there.color, (here, there)
    print("PASS the device list marks which device the keys are about")

    a.focus()
    await pilot.pause()
    select(app.query_one("#packages", ListView), "com.target.app")
    assert await settle(pilot, lambda: a.package == "com.target.app", tries=120), a.package
    assert b.package is None, "package selection leaked to the other panel"
    # The pid only appears once the stats poll has run with a package set.
    assert await settle(pilot, lambda: "4242" in _stats(a), tries=120), _stats(a)
    stats = _stats(a)
    # GB, so the line still fits a panel narrowed by a second one beside it.
    assert "2.5/4.0 GB" in stats, stats
    assert "uid" not in stats, "uid is back in the stats line"
    assert "192.168.1.44" in stats, stats

    # A device that answered and has no network reads `usb`, not `?` — the same
    # answer the ios side gives for the same reason, and `?` is kept for the
    # reading that never happened at all. `adb connect` puts the address in the
    # serial, and then that is the address.
    (TMP / "noroute").touch()
    try:
        assert (await a.stats())["ip"] == "usb", await a.stats()
        async with app._refresh_lock:
            was, a.serial = a.serial, "192.168.1.9:5555"
            try:
                assert (await a.stats())["ip"] == "192.168.1.9", await a.stats()
            finally:
                a.serial = was
        assert a.address({}) == "?", a.address({})
    finally:
        (TMP / "noroute").unlink()
    assert (await a.stats())["ip"] == "192.168.1.44", await a.stats()
    print("PASS the address row reads usb on both families, and ? only when unasked")

    # Clicking into the sidebar takes focus out of every panel. Deriving the
    # active panel from focus alone silently fell back to the first one.
    b.focus()
    await pilot.pause()
    app.query_one("#packages", ListView).focus()
    await pilot.pause()
    assert app.active is b, f"sidebar focus stole the active panel: {app.active}"
    select(app.query_one("#packages", ListView), "com.target.app")
    assert await settle(pilot, lambda: b.package == "com.target.app"), (a.package, b.package)
    pkg_rows = list(app.query_one("#packages", ListView).query(moabile.ValueItem))
    assert next(r for r in pkg_rows if r.has_class("-active")).value == "com.target.app"
    # The sidebar says how much of the list the filter is hiding.
    head = app.query_one("#pkghead")
    assert "2/2" in str(head.render()), str(head.render())
    # The apps installed on the device and not the system's own: -3, which is
    # the half the ios side asks for too.
    assert "com.android.settings" not in b.packages, b.packages
    assert "pm list packages -3" in (TMP / "adb-log").read_text(), "the whole device was listed"
    app.query_one("#filter", Input).value = "target"
    assert await settle(pilot, lambda: "1/2" in str(head.render())), str(head.render())
    app.query_one("#filter", Input).value = ""
    assert await settle(pilot, lambda: "2/2" in str(head.render())), str(head.render())
    # Android is reached over adb: u has nothing to ask for, and says so
    # instead of doing nothing at all.
    b.focus()
    await pilot.pause()
    await pilot.press("u")
    assert await settle(pilot, lambda: "needs no login" in log_text(b)), log_text(b)
    print("PASS selection is per-panel and follows the active panel")
    print("PASS u has nothing to ask for on android, and says so")


async def phase_sidebar_cost(app, pilot) -> None:
    """the package list is rebuilt only when it would come out different."""
    b = app.panel("emulator-5556")
    b.focus()
    await pilot.pause()
    lv, head = app.query_one("#packages", ListView), app.query_one("#pkghead")
    # (no app) plus the two the fake pm lists.
    assert await settle(pilot, lambda: len(lv._nodes) == 3), len(lv._nodes)

    # Picking a package redraws the sidebar. Rebuilding the list to the same
    # rows costs a widget mount each and drops the cursor back to the top.
    was, index = list(lv._nodes), lv.index
    select(lv, "com.other.app")
    assert await settle(pilot, lambda: b.package == "com.other.app"), b.package
    assert list(lv._nodes) == was, "the package list was rebuilt under the cursor"
    assert lv.index != index and lv.index is not None, "the cursor moved back to the top"

    # Typing updates the count at once and the rows on a timer, so a keystroke
    # never pays a mount per package.
    app.show_packages("target", rows=False)
    assert "1/2" in str(head.render()), str(head.render())
    assert len(lv._nodes) == 3, "rows=False rebuilt the list anyway"
    app.query_one("#filter", Input).value = "target"
    assert await settle(pilot, lambda: len(lv._nodes) == 2), len(lv._nodes)
    app.query_one("#filter", Input).value = ""
    assert await settle(pilot, lambda: len(lv._nodes) == 3), len(lv._nodes)
    select(lv, "com.target.app")
    assert await settle(pilot, lambda: b.package == "com.target.app"), b.package

    # When focused, the selected package row has -highlight and -active; its label
    # color must resolve to $background (dark) instead of $accent (orange), avoiding
    # orange-on-orange invisible text.
    active_row = next(r for r in lv.query(moabile.ValueItem) if r.value == "com.target.app")
    assert active_row.has_class("-active")
    lv.focus()
    await pilot.pause()
    bg_color = Color.parse(moabile.DARK.background)
    assert active_row.query_one(moabile.Label).styles.color == bg_color
    b.focus()
    await pilot.pause()
    assert active_row.query_one(moabile.Label).styles.color != bg_color

    # Every row is a widget mount, and a phone with a couple of hundred apps on
    # it paid that on every pause in the filter — the field lagged behind the
    # typing. The drawing is capped and the head says so; the count itself
    # stays the whole truth, or an app past the cap would read as one that is
    # not installed at all.
    kept = b.packages
    b.packages = [f"com.example.app{n:03d}" for n in range(moabile.PACKAGE_ROWS + 60)]
    app.show_packages("")
    assert await settle(pilot, lambda: len(lv._nodes) == moabile.PACKAGE_ROWS + 1,
                        tries=200), len(lv._nodes)
    drawn = str(head.render())
    assert f"{moabile.PACKAGE_ROWS + 60}/{moabile.PACKAGE_ROWS + 60}" in drawn, drawn
    assert f"{moabile.PACKAGE_ROWS} shown" in drawn, drawn
    b.packages = kept
    app.show_packages("")
    assert await settle(pilot, lambda: len(lv._nodes) == 3), len(lv._nodes)
    assert "shown" not in str(head.render()), str(head.render())
    print("PASS the package list is rebuilt only when it changed")
    print("PASS a list too long to mount is capped, and the count still says how many")


async def phase_keys(app, pilot) -> None:
    """the key bar, the help panel, and the two themes."""
    # No command palette: the bar is the only list of commands, so ctrl+p must
    # not open anything and every key in the bar has to be one of ours.
    assert app.ENABLE_COMMAND_PALETTE is False, "the palette is back"
    await pilot.press("ctrl+p")
    await pilot.pause(0.2)
    assert type(app.screen).__name__ != "CommandPalette", app.screen
    shown = [(key.key, key.description) for key in app.query(FooterKey)]
    declared = [
        (b.key, b.description) for b in moabile.MOABile.BINDINGS
        if isinstance(b, moabile.Binding) and b.show and app.check_action(b.action, ()) is not False
    ]
    assert shown and shown == declared[:len(shown)], (shown, declared)
    assert all("palette" not in description for _key, description in shown), shown
    print("PASS the key bar is the only list of commands, and ctrl+p opens nothing")

    # b and h are not in the scrolling part of the bar: they are pinned to its
    # ends, so a terminal too narrow for nineteen keys can never cut off the
    # one key that lists the rest.
    assert not any(key in ("b", "h") for key, _ in shown), shown
    bar = app.query_one("#bar")
    pinned = list(bar.query(moabile.BarKey))
    assert [key.key for key in pinned] == ["b", "h"], pinned
    assert (bar.children[0], bar.children[-1]) == (pinned[0], pinned[1]), bar.children
    assert pinned[0].region.x == bar.region.x, (pinned[0].region, bar.region)
    assert pinned[1].region.right == bar.region.right, (pinned[1].region, bar.region)
    # Worded by the binding, not by a second copy of its words.
    assert "sidebar" in str(pinned[0].render()) and "help" in str(pinned[1].render()), pinned

    # And clickable, the way the keys between them are.
    side = app.query_one("#side")
    await pilot.click(pinned[0])
    assert await settle(pilot, lambda: side.display is False), "clicking b did nothing"
    await pilot.click(pinned[0])
    assert await settle(pilot, lambda: side.display is True), "clicking b left it hidden"
    print("PASS b and h are pinned to the ends of the bottom row, and click")

    assert app.theme == "moabile-dark", app.theme
    # Both themes are the app's own: a Textual release is free to change what
    # its built-ins look like, and the light built-in is white at full brightness.
    assert set(app.available_themes) == {"moabile-dark", "moabile-light"}, app.available_themes
    light = app.available_themes["moabile-light"]
    assert light.dark is False, light
    # Well under white, or it is the glare this theme exists to avoid.
    assert max(int(light.background.lstrip("#")[i:i + 2], 16) for i in (0, 2, 4)) < 0xE0, \
        light.background
    await pilot.press("m")
    assert await settle(pilot, lambda: app.theme == "moabile-light"), app.theme
    await pilot.press("m")
    assert await settle(pilot, lambda: app.theme == "moabile-dark"), app.theme
    print("PASS one dark mode, one light mode, dark by default, m switches")

    await pilot.press("h")
    assert await settle(pilot, lambda: bool(app.screen.query("HelpPanel"))), "no help panel"
    # Every key, including the two the bar does not show: the panel drops
    # Textual's own bindings and keeps ours whether they are in the bar or not,
    # and it is the only place b and h are written down.
    listed = Console(width=80, no_color=True)
    with listed.capture() as caught:
        listed.print(app.screen.query_one("BindingsTable").render_bindings_table())
    rows = caught.get()
    assert all(
        f"{b.key} " in rows or f" {b.description}" in rows
        for b in moabile.MOABile.BINDINGS
        if isinstance(b, moabile.Binding) and app.check_action(b.action, ()) is not False
    ), rows
    assert "sidebar" in rows and "help" in rows, rows
    await pilot.press("h")
    assert await settle(pilot, lambda: not app.screen.query("HelpPanel")), "help panel stuck open"

    # Where the SVG lands is Textual's business; that the key reaches it is ours.
    delivered: list[object] = []
    app.deliver_screenshot = lambda *a, **kw: delivered.append(a)
    await pilot.press("v")
    assert await settle(pilot, lambda: bool(delivered), tries=120), "v took no screenshot"

    # _on_delivery_complete handles screenshot notifications cleanly without markup leaks
    orig_notify = app.notify
    try:
        notifications: list[str] = []
        app.notify = lambda msg, **kw: notifications.append(str(msg))  # type: ignore[assignment]
        ev_none = moabile.events.DeliveryComplete(key="k1", path=None, name="screenshot")
        app._on_delivery_complete(ev_none)
        assert ev_none._no_default_action is True
        assert ev_none._stop_propagation is True
        assert notifications == ["Saved screenshot"]

        ev_path = moabile.events.DeliveryComplete(
            key="k2", path=Path("/tmp/shot.svg"), name="screenshot"
        )
        app._on_delivery_complete(ev_path)
        assert ev_path._no_default_action is True
        assert ev_path._stop_propagation is True
        assert notifications[-1] == "Saved screenshot to /tmp/shot.svg"

        ev_other = moabile.events.DeliveryComplete(key="k3", path=None, name="other")
        app._on_delivery_complete(ev_other)
        assert len(notifications) == 2
    finally:
        app.notify = orig_notify
    print("PASS keys, screenshot and theme each have a key of their own")

    # Boxes are a share of the screen with a ceiling, so a narrow terminal
    # gets a popup with its border intact instead of a full-screen page.
    # FridaArgsScreen first, deliberately: it inherits its CSS, and Textual
    # registers a stylesheet per pushed class — so it used to open unstyled
    # unless a plain AskScreen had been shown before it.
    for maker in (lambda: moabile.FridaArgsScreen("t", "v"),
                  lambda: moabile.ObjectionArgsScreen("t", "v"),
                  lambda: moabile.PresetsScreen("frida"),
                  lambda: moabile.AskScreen("t", "v"),
                  lambda: moabile.ConfirmScreen("q", "y", "n"), lambda: moabile.CodeshareScreen(),
                  lambda: moabile.ScriptScreen(str(TMP))):
        screen = maker()
        app.push_screen(screen)
        assert await settle(pilot, lambda screen=screen: bool(screen.query("#box"))), screen
        box = screen.query_one("#box")
        assert await settle(pilot, lambda box=box: box.size.width > 0), box.size
        outer = box.size.width + box.styles.border.spacing.width + box.styles.padding.width
        assert outer < app.size.width, (type(screen).__name__, outer, app.size.width)
        app.pop_screen()
        await pilot.pause()
    print("PASS every modal stays a bordered popup, never a full-screen page")

    # Modal history navigation: up/down arrows, draft preservation, deduplication
    hist: list[str] = ["cmd1", "cmd2"]
    ask = moabile.AskScreen("history test", "", history=hist)
    app.push_screen(ask)
    assert await settle(pilot, lambda: bool(ask.query("#answer")))
    ans = ask.query_one("#answer", Input)

    # Empty and None history edge cases
    ask_empty = moabile.AskScreen("empty hist", "", history=[])
    ask_empty.action_history_prev()
    ask_empty.action_history_next()
    ask_none = moabile.AskScreen("none hist", "", history=None)
    ask_none.action_history_prev()
    ask_none.action_history_next()

    # Initial state: pressing down at bottom does nothing
    ask.action_history_next()
    assert ans.value == ""

    # User types a draft, then presses up
    ans.value = "my draft"
    await pilot.press("up")
    assert ans.value == "cmd2"

    await pilot.press("up")
    assert ans.value == "cmd1"

    # Up at top stays at top
    await pilot.press("up")
    assert ans.value == "cmd1"

    # Down navigates forward
    await pilot.press("down")
    assert ans.value == "cmd2"

    # Down past newest restores the typed draft
    await pilot.press("down")
    assert ans.value == "my draft"

    # Down past draft stays at draft
    await pilot.press("down")
    assert ans.value == "my draft"

    # Submit deduplicates existing entry and moves to end
    ans.value = "cmd1"
    await pilot.press("enter")
    assert hist == ["cmd2", "cmd1"]

    # Prefilled value matching last entry
    ask_match = moabile.AskScreen("match", "cmd1", history=hist)
    app.push_screen(ask_match)
    assert await settle(pilot, lambda: bool(ask_match.query("#answer")))
    ans_match = ask_match.query_one("#answer", Input)
    await pilot.press("up")
    assert ans_match.value == "cmd2"
    await pilot.press("down")
    assert ans_match.value == "cmd1"
    # Editing prefilled value preserves modified draft
    ans_match.value = "draft_mod"
    await pilot.press("up")
    assert ans_match.value == "cmd1"
    await pilot.press("down")
    assert ans_match.value == "draft_mod"
    await pilot.press("escape")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.AskScreen))

    # Secret screen does not record history
    ask_secret = moabile.AskScreen("secret", "pw", secret=True, history=hist)
    app.push_screen(ask_secret)
    assert await settle(pilot, lambda: bool(ask_secret.query("#answer")))
    ask_secret.query_one("#answer", Input).value = "new_secret"
    await pilot.press("enter")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.AskScreen))
    assert "new_secret" not in hist

    # Empty input does not add to history
    ask_empty_in = moabile.AskScreen("empty in", "", history=hist)
    app.push_screen(ask_empty_in)
    assert await settle(pilot, lambda: bool(ask_empty_in.query("#answer")))
    await pilot.press("enter")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.AskScreen))
    print("PASS modal history navigation restores drafts and deduplicates entries")


async def phase_tools(app, pilot) -> None:
    """the embedded terminal, objection and frida-client."""
    a, b = app.panels

    # The embedded pty: a program that prints, reads a line, and prints again.
    b.focus()
    await pilot.pause()
    b.term.start(["sh", "-c", "echo hello; read x; echo got:$x"])
    assert await settle(pilot, lambda: b.term.running), "process never spawned"
    assert await settle(pilot, lambda: "hello" in term_text(b)), term_text(b)
    assert b.term.running and b.has_class("running")
    for key in ("h", "i", "enter"):
        await pilot.press(key)
    assert await settle(pilot, lambda: not b.term.running), "process never reaped"
    assert not b.has_class("running"), "panel stayed in running layout"
    # What a tool prints stays in the tool's pane: dumping its last screen into
    # the panel log mixed a frida session into the record of what was run.
    assert "got:hi" not in log_text(b), log_text(b)
    assert "sh exited" in log_text(b), log_text(b)
    print("PASS terminal pane runs a program on a pty and forwards keys")

    # A program that exits non-zero pauses the pane so errors can be inspected.
    assert not hasattr(moabile, "TextViewerScreen")
    b.term.start(["sh", "-c", "echo 'fatal failure'; exit 2"])
    assert await settle(pilot, lambda: b.term.exited == 2, tries=200), b.term.exited
    assert b.term.running and b.has_class("running"), "pane closed instead of pausing on exit!=0"
    assert "exited with code 2" in b.term.border_subtitle, b.term.border_subtitle
    assert "fatal failure" in term_text(b), term_text(b)
    # Selection + ctrl+c copies directly without opening any overlay modal
    app._clipboard = ""
    b.term.selection_start = (0, b.term.current_history_start)
    b.term.selection_end = (12, b.term.current_history_start)
    await pilot.press("ctrl+c")
    assert "fatal failure" in app._clipboard
    assert len(app.screen_stack) == 1
    assert b.term.exited == 2
    # ctrl+c with no selection dismisses the paused pane without an overlay
    await pilot.press("ctrl+c")
    assert await settle(pilot, lambda: not b.term.running), "pane did not close on ctrl+c"
    assert not b.has_class("running"), "panel stayed in running layout"
    assert len(app.screen_stack) == 1
    assert "exited with 2 — pane kept open to inspect error" in log_text(b), log_text(b)
    # Also ensure normal dismiss key works on paused pane
    b.term.start(["sh", "-c", "echo 'err2'; exit 2"])
    assert await settle(pilot, lambda: b.term.exited == 2, tries=200), b.term.exited
    await pilot.press("enter")
    assert await settle(pilot, lambda: not b.term.running), "pane did not close on keypress"
    assert not b.has_class("running"), "panel stayed in running layout"
    # An intentional stop or ctrl-c (exit 130) closes cleanly without pausing
    b.term.start(["sh", "-c", "exit 130"])
    assert await settle(pilot, lambda: not b.term.running), "exit 130 paused instead of closing"
    print("PASS terminal pane stays open on non-zero exit until dismissed")

    # The log is the panel and a tool opens under it: what was run stays
    # readable while the REPL is up, instead of scrolling away behind it.
    order = [type(child).__name__ for child in b.children]
    log_name = "LogPane" if "LogPane" in order else "RichLog"
    assert order.index(log_name) < order.index("TerminalPane"), order
    b.term.start(["sh", "-c", "echo both; sleep 20"])
    assert await settle(pilot, lambda: b.has_class("running")), b.has_class("running")
    log_pane = b.query_one(f"#log-{b.uid}", moabile.LogPane)
    assert b.term.region.height and log_pane.region.height, (b.term.region, log_pane.region)
    # Tool pane always opens at 50% height
    assert abs(b.term.region.height - log_pane.region.height) <= 1, (
        b.term.region.height, log_pane.region.height
    )
    initial_term_h = b.term.region.height
    initial_log_h = log_pane.region.height

    # Hovering the divider highlights it; leaving clears the highlight
    b.term.on_mouse_move(events.MouseMove(
        b.term, x=2, y=0, delta_x=0, delta_y=0, button=0,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=b.term.region.y,
    ))
    assert b.term.has_class("-hover-divider")
    b.term.on_mouse_move(events.MouseMove(
        b.term, x=2, y=2, delta_x=0, delta_y=0, button=0,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=b.term.region.y + 2,
    ))
    assert not b.term.has_class("-hover-divider")
    b.term.on_mouse_move(events.MouseMove(
        b.term, x=2, y=0, delta_x=0, delta_y=0, button=0,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=b.term.region.y,
    ))
    b.term.on_leave()
    assert not b.term.has_class("-hover-divider")

    # Dragging the divider UP increases terminal pane height and shrinks log pane
    b.term.on_mouse_down(events.MouseDown(
        b.term, x=2, y=0, delta_x=0, delta_y=0, button=1,
        shift=False, meta=False, ctrl=False, screen_x=2, screen_y=b.term.region.y,
    ))
    assert b.term._resizing and b.term.has_class("-resizing")
    b.term.on_leave()  # leaving while dragging must keep state intact
    b.term.on_mouse_move(events.MouseMove(
        b.term, x=2, y=-5, delta_x=0, delta_y=-5, button=1,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=b.term.region.y - 5,
    ))
    await pilot.pause()
    assert b.term.region.height > initial_term_h, (b.term.region.height, initial_term_h)
    assert log_pane.region.height < initial_log_h, (log_pane.region.height, initial_log_h)

    # Extreme UP clamp keeps minimum log pane height (>= 3)
    b.term.on_mouse_move(events.MouseMove(
        b.term, x=2, y=-50, delta_x=0, delta_y=-50, button=1,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=0,
    ))
    await pilot.pause()
    assert log_pane.region.height >= 3, log_pane.region.height

    # Dragging the divider DOWN shrinks terminal pane and clamps at minimum height
    b.term.on_mouse_move(events.MouseMove(
        b.term, x=2, y=50, delta_x=0, delta_y=50, button=1,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=b.term.region.bottom + 10,
    ))
    await pilot.pause()
    assert b.term.region.height < initial_term_h, (b.term.region.height, initial_term_h)
    assert b.term.region.height >= 6, b.term.region.height
    b.term.on_mouse_up(events.MouseUp(
        b.term, x=2, y=0, delta_x=0, delta_y=0, button=1,
        shift=False, meta=False, ctrl=False, screen_x=2, screen_y=b.term.region.y,
    ))
    assert not b.term._resizing and not b.term.has_class("-resizing")

    # _reset_split releases active drag and clears custom heights on stop/reopen
    b.term._resizing = True
    b.term.stop()
    await pilot.pause()
    assert not b.term._resizing
    assert b.term.styles.inline.height is None and log_pane.styles.inline.height is None
    assert b.term.region.height == 0

    # Reopening a tool pane always resets to 50% height
    b.term.start(["sh", "-c", "echo fifty; sleep 20"])
    assert await settle(pilot, lambda: b.has_class("running")), b.has_class("running")
    assert abs(b.term.region.height - log_pane.region.height) <= 1, (
        b.term.region.height, log_pane.region.height
    )
    b.term.stop()
    await pilot.pause()
    print("PASS the log stays visible and the divider resizes panes while opening at 50%")

    # Multi-pane tabbed tools: concurrent tabs, mouse switch/close, f6/f7, split persistence
    b.start_tool(["sh", "-c", "echo tab_one; sleep 20"], "frida com.target.app")
    assert await settle(pilot, lambda: "tab_one" in term_text(b)), term_text(b)
    p1 = b.term
    assert p1.tab_name == "sh"
    b.start_tool(["sh", "-c", "echo tab_two; sleep 20"], "adb -s emulator-5556 shell")
    assert await settle(pilot, lambda: len(b.panes) == 2 and "tab_two" in term_text(b)), (
        len(b.panes), term_text(b)
    )
    p2 = b.term
    assert p2 is not p1 and p1.has_class("-inactive") and not p2.has_class("-inactive")
    assert "f6/f7: switch" in p2.border_subtitle
    tabs = list(b.query(moabile.ToolTab))
    assert len(tabs) == 2 and tabs[1].has_class("-active")
    # Drag divider on active tab and verify custom split persists when switching tabs
    b._resize_pane_to(p2, b.region.y + 4)
    await pilot.pause()
    split_h = p2.region.height
    # Click tab 1 in tab bar to switch back to p1
    tabs[0].on_mouse_down(events.MouseDown(
        tabs[0], x=1, y=0, delta_x=0, delta_y=0, button=1,
        shift=False, meta=False, ctrl=False,
    ))
    await pilot.pause()
    assert b.term is p1 and not p1.has_class("-inactive") and p2.has_class("-inactive")
    assert abs(p1.region.height - split_h) <= 1, (p1.region.height, split_h)
    # Keyboard f6/f7 switches tabs from TerminalPane and from DevicePanel
    await pilot.press("f7")
    await pilot.pause()
    assert b.term is p2
    b.on_key(events.Key("f6", None))
    await pilot.pause()
    assert b.term is p1
    # Open a 3rd pane and close background tab via x click, then close active tab via middle click
    b.start_tool(["sh", "-c", "echo tab_three; sleep 20"], "objection com.target.app")
    assert await settle(pilot, lambda: len(b.panes) == 3 and "tab_three" in term_text(b)), (
        len(b.panes), term_text(b)
    )
    await pilot.pause()
    p3 = b.term
    tabs = list(b.query(moabile.ToolTab))
    assert len(tabs) == 3
    tabs[1].on_mouse_down(events.MouseDown(
        tabs[1], x=max(0, tabs[1].size.width - 1), y=0, delta_x=0, delta_y=0, button=1,
        shift=False, meta=False, ctrl=False,
    ))
    await pilot.pause()
    assert len(b.panes) == 2 and p2 not in b.panes and b.term is p3
    # Close active tab (p3) via middle click -> switches back to p1
    tabs = list(b.query(moabile.ToolTab))
    tabs[1].on_mouse_down(events.MouseDown(
        tabs[1], x=1, y=0, delta_x=0, delta_y=0, button=2,
        shift=False, meta=False, ctrl=False,
    ))
    await pilot.pause()
    assert len(b.panes) == 1 and b.term is p1 and b.has_class("running")
    # Close last tab -> hides tab bar and resets split
    p1.stop()
    await pilot.pause()
    assert not b.has_class("running") and len(list(b.query(moabile.ToolTab))) == 0
    assert b._split is None
    print("PASS multiple concurrent tool panes open, switch by click/f6/f7, and close cleanly")

    # Running terminal session
    b.term.start(["sh", "-c", "echo 'active terminal session'; sleep 20"])
    assert await settle(pilot, lambda: "active terminal session" in term_text(b)), term_text(b)
    assert b.term.running
    # Scrollback history retains lines that scrolled off the visible screen
    for i in range(50):
        b.term.stream.feed(f"scrollback line {i}\r\n".encode())
    all_rows = list(b.term.vt.history.top) + b.term.get_visible_rows()
    hist_txt = "\n".join("".join(r[x].data for x in sorted(r)) for r in all_rows)
    assert "scrollback line 0" in hist_txt and "scrollback line 49" in hist_txt, hist_txt

    # Interactive scrolling in terminal pane
    assert b.term.history_offset == 0
    b.term.scroll_up(10)
    assert b.term.history_offset == 10
    assert "scroll -10" in b.term.border_subtitle
    b.term.scroll_down(4)
    assert b.term.history_offset == 6
    # Keyboard scrolling
    await pilot.press("shift+home")
    assert b.term.history_offset == len(b.term.vt.history.top)
    await pilot.press("shift+end")
    assert b.term.history_offset == 0
    await pilot.press("shift+pageup")
    assert b.term.history_offset > 0
    await pilot.press("shift+pagedown")
    # Mouse scroll events
    b.term.on_mouse_scroll_up(events.MouseScrollUp(None, 0, 0, 0, 0, 1, False, False, False))
    b.term.on_mouse_scroll_down(events.MouseScrollDown(None, 0, 0, 0, 0, 1, False, False, False))
    # Any normal key typing resets history offset
    b.term.history_offset = 5
    await pilot.press("x")
    assert b.term.history_offset == 0

    # Non-selecting mouse move and mouse up return early
    b.term.on_mouse_move(events.MouseMove(None, 0, 0, 0, 0, 1, False, False, False))
    b.term.on_mouse_up(events.MouseUp(None, 0, 0, 0, 0, 1, False, False, False))

    # Mouse selection & copy-on-select
    b.term.on_mouse_down(events.MouseDown(None, 1, 1, 0, 0, 2, False, False, False))
    b.term.on_mouse_down(events.MouseDown(None, 1, -1, 0, 0, 1, False, False, False))
    b.term.on_mouse_down(
        events.MouseDown(None, 1, b.term.size.height, 0, 0, 1, False, False, False)
    )
    b.term.on_mouse_down(events.MouseDown(None, 2, 2, 0, 0, 1, False, False, False))
    b.term.on_mouse_move(events.MouseMove(None, 10, 2, 0, 0, 1, False, False, False))
    b.term.on_mouse_up(events.MouseUp(None, 10, 2, 0, 0, 1, False, False, False))
    assert b.term.has_selection is True
    sel_text = b.term.get_selected_text()
    assert sel_text != ""

    # Zero-span click clears selection
    b.term.on_mouse_down(events.MouseDown(None, 2, 2, 0, 0, 1, False, False, False))
    b.term.on_mouse_up(events.MouseUp(None, 2, 2, 0, 0, 1, False, False, False))
    assert b.term.has_selection is False

    # clear_selection while selecting releases mouse
    b.term._selecting = True
    b.term.clear_selection()
    assert b.term._selecting is False

    # Backwards / multi-line selection rendering and clamping
    b.term.selection_start = (10, 2)
    b.term.selection_end = (2, 0)
    assert b.term.has_selection is True
    assert b.term.get_selected_text() != ""
    b.term.render()

    b.term.selection_start = (2, 0)
    b.term.selection_end = (10, 2)
    b.term.render()

    cur_start = b.term.current_history_start
    b.term.selection_start = (2, cur_start)
    b.term.selection_end = (10, cur_start + 2)
    b.term.render()

    b.term.selection_end = (0, 9999)
    assert b.term.get_selected_text() != ""

    # Escape clears selection
    b.term.selection_start = (0, 0)
    b.term.selection_end = (5, 0)
    await pilot.press("escape")
    assert b.term.has_selection is False

    # Key press clears active selection
    b.term.selection_start = (0, 0)
    b.term.selection_end = (5, 0)
    await pilot.press("y")
    assert b.term.has_selection is False

    # Smart ctrl+c copies selection and clears it
    b.term.selection_start = (0, 0)
    b.term.selection_end = (10, 0)
    sel_text = b.term.get_selected_text()
    app._clipboard = ""
    await pilot.press("ctrl+c")
    assert app._clipboard == sel_text
    assert b.term.has_selection is False

    # Border subtitle states
    b.term.exited = 1
    b.term._update_border_subtitle()
    assert "exited with code 1" in b.term.border_subtitle
    b.term.exited = None
    b.term.selection_start = (0, 0)
    b.term.selection_end = (5, 0)
    b.term._update_border_subtitle()
    assert "copied selection" in b.term.border_subtitle
    b.term.clear_selection()

    # Empty vt edge cases
    empty_term = moabile.TerminalPane(type("Dummy", (), {"uid": "dummy"})())
    assert empty_term.get_visible_rows() == []
    assert empty_term.current_history_start == 0
    empty_term.scroll_up()
    empty_term.scroll_down()
    empty_term._update_border_subtitle()
    assert empty_term.border_subtitle == ""

    # _resize_pane_to tiny region guard / missing LogPane guard and _resize_vt branch coverage
    tiny_lp = b.query_one(f"#log-{b.uid}", moabile.LogPane)
    with patch.object(type(tiny_lp), "region", new_callable=PropertyMock, return_value=Region(0, 0, 40, 1)), \
         patch.object(type(b.term), "region", new_callable=PropertyMock, return_value=Region(0, 1, 40, 1)):
        b._resize_pane_to(b.term, 0)
    moabile.DevicePanel("unmounted", app)._resize_pane_to(empty_term, 10)

    saved_vt = b.term.vt
    saved_fd = b.term.fd
    saved_exited = b.term.exited
    try:
        vt = moabile.pyte.HistoryScreen(20, 8, history=100)
        stream = moabile.pyte.ByteStream(vt)
        for idx in range(7):
            stream.feed(f"line-{idx}\r\n".encode())
        b.term.vt = vt
        # Shrink vertically with cursor.y >= new_rows (rolls top lines to history.top)
        b.term._resize_vt(5, 20)
        assert vt.lines == 5 and len(vt.history.top) > 0
        # Shrink vertically with cursor.y < new_rows (drop == 0)
        vt.cursor.y = 1
        hist_before = len(vt.history.top)
        b.term._resize_vt(3, 20)
        assert vt.lines == 3 and len(vt.history.top) == hist_before
        # Grow vertically with history.top available (pulls lines back from history)
        b.term._resize_vt(7, 20)
        assert vt.lines == 7
        # Shrink horizontally trims columns and clamps cursor.x
        vt.cursor.x = 18
        b.term._resize_vt(7, 10)
        assert vt.columns == 10 and vt.cursor.x == 9
        # Paused exited pane (fd=None) resizes without SIGWINCH
        b.term.exited = 2
        b.term.fd = None
        b.term.on_resize()
    finally:
        b.term.vt = saved_vt
        b.term.fd = saved_fd
        b.term.exited = saved_exited

    # ctrl+shift+c copies text
    app._clipboard = ""
    await pilot.press("ctrl+shift+c")
    assert app._clipboard != ""

    # Paste
    b.term.history_offset = 5
    b.term.on_paste(events.Paste("echo pasted\n"))
    assert b.term.history_offset == 0
    saved_fd = b.term.fd
    b.term.fd = None
    b.term.on_paste(events.Paste("echo pasted\n"))
    b.term.fd = saved_fd

    # TerminalPane selection with auto-scroll and global key shortcuts while running
    b.term._selecting = True
    b.term.selection_start = (0, 0)
    b.term.selection_end = (5, 0)
    assert b.term.has_selection
    assert b.term.selection_bounds == (0, 0, 5, 0)
    b.term.on_mouse_move(events.MouseMove(b.term, x=5, y=-2, delta_x=0, delta_y=0, button=1,
                                          ctrl=False, meta=False, shift=False,
                                          screen_x=5, screen_y=-2))
    rows = len(b.term.get_visible_rows())
    b.term.on_mouse_move(events.MouseMove(b.term, x=5, y=rows + 5, delta_x=0, delta_y=0,
                                          button=1, ctrl=False, meta=False, shift=False,
                                          screen_x=5, screen_y=rows + 5))
    b.term.on_mouse_scroll_up(events.MouseScrollUp(b.term, x=5, y=0, delta_x=0, delta_y=0,
                                                   button=1, shift=False, meta=False, ctrl=False))
    b.term.on_mouse_scroll_down(events.MouseScrollDown(b.term, x=5, y=0, delta_x=0, delta_y=0,
                                                       button=1, shift=False, meta=False,
                                                       ctrl=False))
    b.term.clear_selection()

    cur_start = b.term.current_history_start
    b.term.selection_start = (0, cur_start)
    b.term.selection_end = (5, cur_start)
    t_rendered = b.term.render()
    assert any(s.style and s.style.reverse for s in t_rendered.spans)
    app.on_key(events.Key("ctrl+shift+c", "ctrl+shift+c"))
    b.term.selection_start = (0, cur_start)
    b.term.selection_end = (5, cur_start)
    app.on_key(events.Key("ctrl+c", "ctrl+c"))
    b.term.selection_start = (0, cur_start)
    b.term.selection_end = (5, cur_start)
    app.on_key(events.Key("escape", "escape"))
    assert not b.term.has_selection

    b.term.on_mouse_down(events.MouseDown(b.term, x=2, y=0, delta_x=0, delta_y=0, button=1,
                                          shift=False, meta=False, ctrl=False))
    b.term.on_mouse_up(events.MouseUp(b.term, x=2, y=0, delta_x=0, delta_y=0, button=1,
                                      shift=False, meta=False, ctrl=False))
    assert not b.term.has_selection

    # Click at top-left content cell (x=1, y=1) maps to (0, 0) with zero offset
    b.term.on_mouse_down(events.MouseDown(b.term, x=1, y=1, delta_x=0, delta_y=0, button=1,
                                          shift=False, meta=False, ctrl=False))
    assert b.term.selection_start == (0, b.term.current_history_start)
    b.term.on_mouse_up(events.MouseUp(b.term, x=1, y=1, delta_x=0, delta_y=0, button=1,
                                      shift=False, meta=False, ctrl=False))
    assert not b.term.has_selection

    b.term.stop()
    await pilot.pause()
    print("PASS terminal copy-on-select, smart clipboard and scrollback retain lines")

    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    await pilot.press("enter")
    await confirm(pilot, app, "y")
    assert await settle(pilot, lambda: b.term.argv[:1] == ["objection"], tries=300), b.term.argv
    assert (TMP / "monkey").exists(), "app was never started before attaching"
    # -g and explore are deprecated upstream; -n and start replace them. And -n
    # is the pid, not the package: objection resolves a name through frida's
    # application list, which carries a pid only for an app frida is already
    # holding — on a phone that is the difference between attaching and exit 1.
    assert b.term.argv == ["objection", "-S", "emulator-5556", "-n", "4242", "start"], b.term.argv
    # Which leaves the pane's border to say which app it is.
    assert "com.target.app" in b.term.label and "4242" in b.term.label, b.term.label
    print("PASS objection starts the app and attaches to its pid, in the panel")

    # An app with no launcher activity: monkey says so and exits 0 anyway, and
    # that sentence is the difference between "would not start" and knowing why.
    (TMP / "nolauncher").touch()
    (TMP / f"running-{b.serial}").unlink(missing_ok=True)
    assert not await b.launch_app(), "an app that cannot be started reported a launch"
    assert "No activities found" in log_text(b), log_text(b)
    # And o says so at once instead of watching the process table for ten
    # seconds: nothing here can start it, so there is nothing to wait for.
    began = time.monotonic()
    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    await pilot.press("enter")
    assert await settle(pilot, lambda: "cannot be started from here" in log_text(b),
                        tries=200), log_text(b)
    assert time.monotonic() - began < 5, "waited for a launch that was never asked for"
    (TMP / "nolauncher").unlink()
    (TMP / f"running-{b.serial}").touch()
    print("PASS an app with no launcher activity says so, rather than not starting")

    # objection startup command and script arguments
    b.term.stop()
    await pilot.pause()
    test_obj_script = TMP / "obj_hook.js"
    test_obj_script.write_text("// obj hook")
    b.script_dir = str(TMP)

    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    await pilot.press("ctrl+o")
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    obj_picker = app.screen
    obj_entries = obj_picker.side.query_one(ListView)
    select(obj_entries, "obj_hook.js")
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    obj_in = app.screen.query_one("#answer", Input)
    assert "--startup-script" in obj_in.value
    obj_in.value = f'{obj_in.value} --startup-command "android sslpinning disable"'
    await pilot.press("enter")
    assert await settle(pilot, lambda: b.term.argv[:1] == ["objection"], tries=300), b.term.argv
    assert "--startup-command" in b.term.argv and "android sslpinning disable" in b.term.argv
    assert "--startup-script" in b.term.argv and str(test_obj_script) in b.term.argv
    b.term.stop()
    await pilot.pause()

    # objection unparsable arguments rejected
    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    app.screen.query_one("#answer", Input).value = 'a "unbalanced'
    await pilot.press("enter")
    assert await settle(pilot, lambda: "bad objection arguments" in log_text(b))

    # objection args cancelled on escape and history recalled
    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    await pilot.press("up")
    assert "--startup-command" in app.screen.query_one("#answer", Input).value
    await pilot.press("escape")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.ObjectionArgsScreen))
    print("PASS objection accepts startup parameters and rejects bad arguments")

    # Package list responsive layout: height is auto and does not overflow apps box
    assert "#packages {" in moabile.MOABile.CSS
    assert "scrollbar-size-vertical: 1;" in moabile.MOABile.CSS
    pkgs_lv = app.query_one("#packages")
    apps_box = app.query_one("#apps")
    assert pkgs_lv.region.bottom <= apps_box.region.bottom
    app.on_resize(events.Resize(Size(80, 14), Size(80, 14)))
    assert pkgs_lv.styles.max_height.value is not None and pkgs_lv.styles.max_height.value <= 4
    app.on_resize(events.Resize(app.size, app.size))
    print("PASS package list does not overflow on small screen heights")

    (TMP / "frida-up").touch()
    app.action_frida_client()
    # The app is up from the objection test, so s asks which of the two it is.
    await confirm(pilot, app, "n")               # spawn it again
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    app.screen.query_one("#answer", Input).value = 'a "unbalanced'
    await pilot.press("enter")
    assert await settle(pilot, lambda: "bad frida arguments" in log_text(b))
    print("PASS frida-client rejects unparsable arguments")

    # frida args history recalled
    app.action_frida_client()
    await confirm(pilot, app, "n")
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    await pilot.press("up")
    assert app.screen.query_one("#answer", Input).value == 'a "unbalanced'
    await pilot.press("escape")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FridaArgsScreen))

    # The spawn is deferred a frame, so a second press used to start a second
    # process and orphan the first, whose pty nobody would ever close.
    b.term.start(["sh", "-c", "sleep 31"])
    b.term.start(["sh", "-c", "sleep 32"])
    assert await settle(pilot, lambda: b.term.running), "nothing started"
    assert b.term.argv == ["sh", "-c", "sleep 31"], b.term.argv
    assert "already running" in log_text(b), log_text(b)
    b.term.stop()
    await pilot.pause()
    print("PASS a second start is refused while one is pending")

    # pyte's resize() wipes the screen, so a resize to the same size must be
    # a no-op or every repaint of the layout would erase the program output.
    b.term.start(["sh", "-c", "echo sized; sleep 20"])
    # Generous: this waits on a fork, a layout pass and a pty read.
    assert await settle(pilot, lambda: "sized" in term_text(b), tries=200), term_text(b)
    assert b.term.vt.lines == max(5, b.term.content_size.height)
    assert b.term.vt.columns == max(20, b.term.content_size.width)
    before = (b.term.vt.lines, b.term.vt.columns)
    b.term.on_resize()
    assert (b.term.vt.lines, b.term.vt.columns) == before
    assert "sized" in term_text(b), "a same-size resize wiped the screen"
    await pilot.resize_terminal(150, 45)
    assert await settle(pilot, lambda: (b.term.vt.lines, b.term.vt.columns) != before), before
    assert b.term.running, "the tool died on resize"
    b.term.stop()
    await pilot.pause()
    print("PASS the terminal pane resizes without wiping on a no-op")

    # A tool the system cannot run at all must be reported, not swallowed —
    # and in the panel's log is not enough when that panel is scrolled away.
    said: list[str] = []
    spoke, app.notify = app.notify, lambda message, **_kw: said.append(message)
    try:
        b.term.start(["/nonexistent/tool", "--go"])
        assert await settle(pilot, lambda: "/nonexistent/tool" in log_text(b)), log_text(b)
        assert any("/nonexistent/tool" in note for note in said), said
    finally:
        app.notify = spoke
    assert not b.term.running and not b.has_class("running")
    print("PASS a tool that cannot be executed is reported, on screen too")

    # f8 hands the keyboard back without killing what is running: every other
    # key belongs to the child process, ctrl+c included.
    b.term.start(["sh", "-c", "sleep 25"])
    assert await settle(pilot, lambda: b.term.running, tries=200), "nothing started"
    # settle, not a bare assert: focus goes through the message loop, so the
    # frame that sees the process running is not always the one holding it yet.
    assert await settle(pilot, lambda: b.term.has_focus), "the pane did not take the keyboard"
    assert app.query_one("#barkey-b").display is False
    assert app.query_one("#barkey-h").display is False
    assert app.check_action("quit", ()) is False
    assert app.check_action("leave_terminal", ()) is True
    await pilot.press("f8")
    assert await settle(pilot, lambda: b.has_focus), app.focused
    assert app.query_one("#barkey-b").display is True
    assert app.query_one("#barkey-h").display is True
    assert app.check_action("quit", ()) is not False
    assert b.term.running, "f8 killed the tool"
    await pilot.press("k")                   # an app key, now that it can land
    assert await settle(pilot, lambda: log_text(b) == ""), log_text(b)
    b.term.stop()
    await pilot.pause()
    print("PASS f8 leaves the pane with the tool still running")

    # t is a shell on the device, through su where there is root, with a
    # prompt that names the device, the directory, and which of the two it is.
    await pilot.press("t")
    assert await settle(pilot, lambda: b.term.argv[:1] == ["adb"]), b.term.argv
    assert b.term.argv[:5] == ["adb", "-s", "emulator-5556", "shell", "-t"], b.term.argv
    root_shell = b.term.argv[5]
    # su -p, never su -c: -c runs in a new session, and a shell with no
    # controlling terminal greets you with two warnings about job control.
    assert (
        root_shell
        == "export ENV= PS1='emu64x:$PWD # '; su -p -c true 2>/dev/null && exec su -p || exec su"
    ), root_shell
    assert b.term.border_title == " adb -s emulator-5556 shell su ", b.term.border_title
    b.term.stop()
    await pilot.pause()
    a.focus()
    await pilot.pause()
    await pilot.press("t")               # 5554 has no root: a plain shell, $ not #
    assert await settle(pilot, lambda: a.term.argv[:1] == ["adb"]), a.term.argv
    assert a.term.argv[:5] == ["adb", "-s", "emulator-5554", "shell", "-t"], a.term.argv
    # No -i either: a pty on stdin makes a shell interactive by itself.
    assert a.term.argv[5] == "export ENV= PS1='emu64x:$PWD $ '; exec sh", a.term.argv[5]
    assert "su" not in a.term.argv[5], a.term.argv[5]
    # What is shown for it says what it is, not how the prompt gets set, and
    # it sits off the rule the way the panel title sits off its border.
    assert a.term.border_title == " adb -s emulator-5554 shell ", a.term.border_title
    assert "PS1" not in log_text(a), log_text(a)
    assert "$ adb -s emulator-5554 shell" in log_text(a), log_text(a)
    a.term.stop()
    await pilot.pause()
    b.focus()
    await pilot.pause()
    print("PASS t opens a device shell, su where the device is rooted")

    # scrcpy is an external window: toggling it must track and reap the process.
    app.action_mirror()
    assert await settle(pilot, lambda: b.mirror is not None), log_text(b)
    window = b.mirror
    app.action_mirror()
    assert await settle(pilot, lambda: b.mirror is None), log_text(b)
    # returncode, not wait() or poll(): both of those reap it themselves, which
    # is how closing the window while leaving a zombie behind went unnoticed.
    assert window.returncode is not None, "the scrcpy window was left unreaped"
    print("PASS scrcpy is toggled and its process tracked")

    # A tool stopped from the app must be reaped, not left as a zombie.
    b.term.start(["sh", "-c", "sleep 30"])
    assert await settle(pilot, lambda: b.term.running), "long-running tool never started"
    stopped = b.term.proc
    b.term.stop()
    # returncode, not poll(): poll() reaps the process itself, so a zombie
    # stop() failed to wait on would pass the very check that names it.
    assert stopped.returncode is not None, "stopping a tool left a zombie behind"
    assert not b.has_class("running")
    print("PASS a stopped tool is killed and reaped")

    # frida-client asks for its arguments, remembers them, and runs in the pane.
    app.action_frida_client()
    await confirm(pilot, app, "n")               # spawn it again
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    answer = app.screen.query_one("#answer", Input)
    assert answer.value == 'a "unbalanced', "the prompt does not come back prefilled"
    answer.value = "--codeshare ub3rsick/rootbeer-root-detection-bypass -l src/bypass.js"
    await pilot.press("enter")
    assert await settle(pilot, lambda: b.term.argv[:1] == ["frida"], tries=300), b.term.argv
    assert b.term.argv == ["frida", "-D", "emulator-5556", "-f", "com.target.app",
                           "--codeshare", "ub3rsick/rootbeer-root-detection-bypass",
                           "-l", "src/bypass.js"], b.term.argv
    assert b.frida_args.startswith("--codeshare"), "arguments not remembered"
    print("PASS frida-client prompts for arguments and runs them in the pane")

    # An app already up can be attached to rather than spawned again: -p, and
    # whatever it is in the middle of survives — the session it is logged into,
    # the screen it is on. It is also the only way to read what the device log
    # does not carry, since a script on the running process sees it where it is
    # made. Enter and escape keep the spawn, which is what s always did.
    app.action_frida_client()
    await confirm(pilot, app, "y")               # attach to the running one
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    # Still a --codeshare line: what the panel remembers is asserted two phases
    # further down, and it is the same field either way it was started.
    app.screen.query_one("#answer", Input).value = "--codeshare user/logger -l hooks.js"
    await pilot.press("enter")
    assert await settle(pilot, lambda: b.term.argv[:1] == ["frida"], tries=300), b.term.argv
    assert b.term.argv == ["frida", "-D", "emulator-5556", "-p", "4242",
                           "--codeshare", "user/logger", "-l", "hooks.js"], b.term.argv
    assert "com.target.app" in b.term.label and "4242" in b.term.label, b.term.label
    b.term.stop()
    await pilot.pause()
    print("PASS s attaches to an app that is already running, or spawns it again")


async def phase_scripts(app, pilot) -> None:
    """picking -l scripts off the disk and --codeshare slugs off the site."""
    _, b = app.panels
    b.focus()
    await pilot.pause()

    scripts = TMP / "scripts"
    (scripts / "sub").mkdir(parents=True, exist_ok=True)
    (scripts / "hook.js").write_text("// hook")
    (scripts / "notes.txt").write_text("not a script")
    (scripts / "sub" / "deep.js").write_text("// deep")
    b.script_dir = str(scripts)

    app.action_frida_client()
    await confirm(pilot, app, "n")               # spawn it again
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    prompt = app.screen
    prompt.query_one("#answer", Input).value = ""

    await pilot.press("ctrl+o")
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    picker = app.screen
    entries = picker.side.query_one(ListView)
    # Directories first, .js only: notes.txt has no business in this list.
    assert await settle(pilot, lambda: [n.value for n in entries._nodes] == ["sub/", "hook.js"]), \
        [n.value for n in entries._nodes]
    select(entries, "sub/")
    assert await settle(pilot, lambda: picker.side.path == str(scripts / "sub"))
    await pilot.press("backspace")
    assert await settle(pilot, lambda: picker.side.path == str(scripts))
    select(entries, "hook.js")
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    assert prompt.query_one("#answer", Input).value == f"-l {scripts}/hook.js", \
        prompt.query_one("#answer", Input).value
    print("PASS -l scripts are picked off a local directory listing")

    await pilot.press("ctrl+g")
    assert await on_screen(pilot, app, moabile.CodeshareScreen)
    share = app.screen
    hits = share.query_one("#hits", ListView)
    assert await settle(pilot, lambda: len(hits) == 3), [n.value for n in hits._nodes]
    assert "ub3rsick/rootbeer-root-detection-bypass" in [n.value for n in hits._nodes]
    assert share.pages == 4, share.pages          # from the site's own pager
    await pilot.press("ctrl+n")
    assert await settle(pilot, lambda: share.page == 2)
    assert "page=2" in (TMP / "curl-log").read_text(), "the next page was never fetched"
    await pilot.press("ctrl+b")
    assert await settle(pilot, lambda: share.page == 1)
    print("PASS codeshare browse pages through the site")

    needle = share.query_one("#needle", Input)
    needle.focus()
    needle.value = "rootbeer"
    await pilot.press("enter")
    assert await settle(pilot, lambda: share.needle == "rootbeer"
                        and len(hits) == moabile.CODESHARE_PAGE), (share.needle, len(hits))
    assert share.pages == 2, share.pages          # 15 hits cut into pages of 10
    fetched = (TMP / "curl-log").read_text().count("query=rootbeer")
    await pilot.press("ctrl+n")
    assert await settle(pilot, lambda: share.page == 2
                        and len(hits) == 15 - moabile.CODESHARE_PAGE), len(hits)
    assert (TMP / "curl-log").read_text().count("query=rootbeer") == fetched, \
        "search paged by downloading everything again"
    select(hits, "rootbeer/hit-13")
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    assert prompt.query_one("#answer", Input).value.endswith("--codeshare rootbeer/hit-13"), \
        prompt.query_one("#answer", Input).value
    print("PASS codeshare search pages locally and returns a slug")

    # No hits is an answer, not a failure: the page parses to nothing and the
    # list has to say so instead of reporting the site as unreachable.
    (TMP / "nohits").touch()
    await pilot.press("ctrl+g")
    assert await on_screen(pilot, app, moabile.CodeshareScreen)
    empty = app.screen
    rows, needle = empty.query_one("#hits", ListView), empty.query_one("#needle", Input)
    needle.focus()
    needle.value = "zzqqxx7"
    await pilot.press("enter")
    assert await settle(pilot, lambda: empty.needle == "zzqqxx7" and empty.found == [])
    assert len(rows) == 1 and rows._nodes[0].value == "", [n.value for n in rows._nodes]
    assert "unreachable" not in str(empty.query_one("#where").render()), \
        "an empty search read as an error"
    assert empty.pages == 1, empty.pages
    await pilot.press("escape")
    (TMP / "nohits").unlink()
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    print("PASS a search with no hits shows an empty list, not an error")

    # A dead network has to say so in the panel, not hang or take the app down.
    (TMP / "netdown").touch()
    await pilot.press("ctrl+g")
    assert await on_screen(pilot, app, moabile.CodeshareScreen)
    down = app.screen
    assert await settle(pilot, lambda: "unreachable" in str(down.query_one("#where").render())), \
        str(down.query_one("#where").render())
    await pilot.press("escape")
    (TMP / "netdown").unlink()
    assert await on_screen(pilot, app, moabile.FridaArgsScreen)
    print("PASS a codeshare fetch that fails is reported, not swallowed")

    await pilot.press("escape")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FridaArgsScreen))
    assert b.term.argv[:1] != ["frida"] or not b.term.running, "cancelling still started frida"
    assert b.script_dir == str(scripts), b.script_dir
    print("PASS the script directory is kept per device, for as long as the run lasts")


async def phase_presets(app, pilot) -> None:
    """opt-in persistent presets for frida and objection arguments."""
    _, b = app.panels
    b.focus()
    b.package = "com.target.app"
    await pilot.pause()

    assert moabile.PRESETS == TMP / ".config" / "moabile" / "presets.json", moabile.PRESETS
    assert not moabile.PRESETS.exists() and not moabile.CONFIG.exists(), \
        "presets file created before user ever saved one"

    said: list[str] = []
    spoke, app.notify = app.notify, lambda message, **_kw: said.append(message)
    try:
        # 1. Frida presets: empty guards, save, cancel, overwrite, load & append
        app.action_frida_client()
        await confirm(pilot, app, "n")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        prompt = app.screen
        inp = prompt.query_one("#answer", Input)
        inp.value = ""

        await pilot.press("ctrl+s")
        assert await settle(pilot, lambda: any("before saving" in m for m in said)), said
        assert not moabile.PRESETS.exists()

        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        ps = app.screen
        lv = ps.query_one("#presets", ListView)
        assert not ps.entries and len(lv) == 1 and lv._nodes[0].value == ""
        await pilot.press("enter")
        await pilot.press("a")
        await pilot.press("d")
        assert isinstance(app.screen, moabile.PresetsScreen)
        await pilot.press("q")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)

        # Save long (>120 chars) preset "ssl+root" to verify ellipsis truncation too
        group = (
            "-l bypass-secure-flag.js -l root-bypass.js"
            " --codeshare akabe1/ssl-pinning-very-long-preset-argument-preview-ellipsis-check-123456"
        )
        inp.value = group
        # Cancel name prompt -> nothing saved
        await pilot.press("ctrl+s")
        assert await on_screen(pilot, app, moabile.AskScreen)
        await pilot.press("escape")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert not moabile.PRESETS.exists()

        # Save "ssl+root"
        await pilot.press("ctrl+s")
        assert await on_screen(pilot, app, moabile.AskScreen)
        app.screen.query_one("#answer", Input).value = "ssl+root"
        await pilot.press("enter")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert await settle(pilot, lambda: moabile.PRESETS.exists())
        assert stat.S_IMODE(moabile.PRESETS.stat().st_mode) == 0o600
        saved = json.loads(moabile.PRESETS.read_text(encoding="utf-8"))
        assert saved == {"frida": {"ssl+root": group}}, saved

        # Save second preset "extra", then test overwrite cancel & confirm
        inp.value = "-l first.js"
        await pilot.press("ctrl+s")
        assert await on_screen(pilot, app, moabile.AskScreen)
        app.screen.query_one("#answer", Input).value = "extra"
        await pilot.press("enter")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert await settle(
            pilot,
            lambda: json.loads(moabile.PRESETS.read_text())["frida"].get("extra") == "-l first.js",
        )

        inp.value = "-l extra.js"
        await pilot.press("ctrl+s")
        assert await on_screen(pilot, app, moabile.AskScreen)
        app.screen.query_one("#answer", Input).value = "extra"
        await pilot.press("enter")
        await confirm(pilot, app, "n")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert json.loads(moabile.PRESETS.read_text())["frida"]["extra"] == "-l first.js"

        await pilot.press("ctrl+s")
        assert await on_screen(pilot, app, moabile.AskScreen)
        app.screen.query_one("#answer", Input).value = "extra"
        await pilot.press("enter")
        await confirm(pilot, app, "y")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert await settle(
            pilot,
            lambda: json.loads(moabile.PRESETS.read_text())["frida"].get("extra") == "-l extra.js",
        )

        # Pick with enter (replace) then append with a
        inp.value = "-l temporary.js"
        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        lv = app.screen.query_one("#presets", ListView)
        # Sorted case-insensitively: "extra", then "ssl+root"
        names = [getattr(n, "value", None) for n in lv._nodes]
        assert names == ["extra", "ssl+root"], names
        assert "…" in str(lv._nodes[1].query_one(Label).render())
        select(lv, "ssl+root")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert inp.value == group, inp.value

        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        lv = app.screen.query_one("#presets", ListView)
        lv.index = 0
        await pilot.press("a")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        assert inp.value == f"{group} -l extra.js", inp.value

        await pilot.press("escape")
        assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FridaArgsScreen))

        # 2. Objection presets are separate from Frida presets
        app.action_objection()
        assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
        oinp = app.screen.query_one("#answer", Input)
        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        assert not app.screen.entries, "frida presets leaked into objection"
        await pilot.press("escape")
        assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)

        obj_group = '--startup-command "android sslpinning disable" --startup-script /tmp/x.js'
        oinp.value = obj_group
        await pilot.press("ctrl+s")
        assert await on_screen(pilot, app, moabile.AskScreen)
        app.screen.query_one("#answer", Input).value = "android-ssl"
        await pilot.press("enter")
        assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
        assert await settle(
            pilot, lambda: "objection" in json.loads(moabile.PRESETS.read_text()),
        )

        oinp.value = "other"
        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        await pilot.press("enter")
        assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
        assert oinp.value == obj_group, oinp.value

        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        await pilot.press("a")
        assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
        assert oinp.value == f"{obj_group} {obj_group}", oinp.value

        # Delete objection preset (cancel once, then confirm); frida presets remain
        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        await pilot.press("d")
        await confirm(pilot, app, "n")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        assert "android-ssl" in app.screen.entries
        await pilot.press("d")
        await confirm(pilot, app, "y")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        assert await settle(pilot, lambda: not app.screen.entries)
        assert "objection" not in json.loads(moabile.PRESETS.read_text())
        await pilot.press("escape")
        assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
        await pilot.press("escape")
        assert await settle(pilot, lambda: not isinstance(app.screen, moabile.ObjectionArgsScreen))

        # 3. Error paths in ArgsScreen / PresetsScreen + lazy removal of presets.json
        corrupt_dir = TMP / "preset-err"
        corrupt_dir.mkdir(exist_ok=True)
        bad_file = corrupt_dir / "presets.json"
        bad_file.write_text("{corrupt", encoding="utf-8")

        # UI read error on save + UI write error on save + UI delete error
        app.action_frida_client()
        await confirm(pilot, app, "n")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        app.screen.query_one("#answer", Input).value = "-l test.js"
        with patch.object(moabile, "PRESETS", bad_file):
            await pilot.press("ctrl+p")
            assert await on_screen(pilot, app, moabile.PresetsScreen)
            assert not app.screen.entries
            where = str(app.screen.query_one("#where", Static).render())
            assert "presets" in where and "·  0" not in where, where
            await pilot.press("escape")
            assert await on_screen(pilot, app, moabile.FridaArgsScreen)
            await pilot.press("ctrl+s")
            assert await on_screen(pilot, app, moabile.AskScreen)
            app.screen.query_one("#answer", Input).value = "broken"
            await pilot.press("enter")
            assert await on_screen(pilot, app, moabile.FridaArgsScreen)
            assert await settle(pilot, lambda: any("could not read presets" in m for m in said))

        with patch("os.replace", side_effect=OSError("disk full")):
            await pilot.press("ctrl+s")
            assert await on_screen(pilot, app, moabile.AskScreen)
            app.screen.query_one("#answer", Input).value = "fail-write"
            await pilot.press("enter")
            assert await on_screen(pilot, app, moabile.FridaArgsScreen)
            assert await settle(pilot, lambda: any("could not save preset" in m for m in said))
        assert not [p for p in moabile.CONFIG.iterdir() if p.name.startswith(".presets-")]

        await pilot.press("ctrl+p")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        # Delete first preset cleanly, then trigger unlink OSError on the last preset
        app.screen.query_one("#presets", ListView).index = 0
        await pilot.press("d")
        await confirm(pilot, app, "y")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        assert await settle(pilot, lambda: list(app.screen.entries) == ["ssl+root"])

        with patch.object(moabile.Path, "unlink", side_effect=OSError("locked")):
            await pilot.press("d")
            await confirm(pilot, app, "y")
            assert await on_screen(pilot, app, moabile.PresetsScreen)
            assert await settle(pilot, lambda: any("could not delete preset" in m for m in said))

        # Now cleanly delete the last remaining Frida preset -> file & dir disappear
        await pilot.press("d")
        await confirm(pilot, app, "y")
        assert await on_screen(pilot, app, moabile.PresetsScreen)
        assert await settle(pilot, lambda: not moabile.PRESETS.exists() and not moabile.CONFIG.exists())
        await pilot.press("escape")
        assert await on_screen(pilot, app, moabile.FridaArgsScreen)
        await pilot.press("escape")
        assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FridaArgsScreen))

        # 4. Unit edge cases on storage helpers
        with patch.object(moabile, "PRESETS", bad_file):
            assert moabile.save_preset("frida", "x", "-l a.js") is not None
            assert moabile.delete_preset("frida", "x") is not None
            bad_file.write_text("[]", encoding="utf-8")
            _, err = moabile._read_presets()
            assert err == "presets file must be a JSON object", err
            bad_file.write_text(json.dumps({
                "badgroup": "not-a-dict",
                "emptygroup": {"   ": "-l a.js", "blank": "   ", "num": 42},
                "frida": {"ok": "-l a.js"},
            }), encoding="utf-8")
            parsed, err = moabile._read_presets()
            assert err is None and parsed == {"frida": {"ok": "-l a.js"}}, (parsed, err)
            assert moabile.delete_preset("frida", "missing") is None
            with patch.object(moabile.Path, "unlink", side_effect=OSError("ro")):
                assert moabile._write_presets({}) == "ro"
        shutil.rmtree(corrupt_dir, ignore_errors=True)
        print("PASS opt-in presets save, load, append, isolate frida/objection, and clean up")
    finally:
        app.notify = spoke


async def phase_apk(app, pilot) -> None:
    """installing an apk off the host, and saving one back onto it."""
    _, b = app.panels
    b.package = "com.target.app"
    b.focus()
    await pilot.pause()

    apks = TMP / "apks"
    (apks / "sub").mkdir(parents=True, exist_ok=True)
    (apks / "app.apk").write_text("PK")
    (apks / "notes.txt").write_text("not an apk")
    b.local_dir = str(apks)

    # A refused install exits 0 and says "Failure": that has to read as one.
    (TMP / "badapk").touch()
    app.action_install()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    entries = app.screen.side.query_one(ListView)
    # Directories first, .apk only: notes.txt has no business in this list.
    assert await settle(pilot, lambda: [n.value for n in entries._nodes] == ["sub/", "app.apk"]), \
        [n.value for n in entries._nodes]
    select(entries, "app.apk")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "INSTALL_FAILED_INVALID_APK" in log_text(b)), log_text(b)
    assert "com.fresh.app" not in b.packages, "a failed install still refreshed the list"
    (TMP / "badapk").unlink()
    (TMP / "resigned").touch()
    rc, out = await b.install("/tmp/repackaged.apk")
    assert rc != 0 and "uninstall com.target.app" in out, out
    assert "removes the app's data too" in out, out
    (TMP / "resigned").unlink()
    print("PASS a signature that does not match names the one thing that fixes it")

    app.action_install()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    select(app.screen.side.query_one(ListView), "app.apk")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "Success" in log_text(b)), log_text(b)
    assert f"install -r {apks}/app.apk" in (TMP / "adb-log").read_text()
    # Installed means installable: the sidebar list has to know about it.
    assert await settle(pilot, lambda: "com.fresh.app" in b.packages), b.packages

    # Cancelling installs nothing.
    before = (TMP / "adb-log").read_text().count("install -r")
    app.action_install()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    await pilot.press("escape")
    await pilot.pause()
    assert (TMP / "adb-log").read_text().count("install -r") == before, "escape still installed"

    # Saving an apk: base and split, named after the package, into a directory.
    app.action_save_app()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    picker = app.screen
    assert picker.pick_dir
    # A file is not a destination — enter on one must not answer the picker.
    select(picker.side.query_one(ListView), "app.apk")
    await pilot.pause()
    assert app.screen is picker, "a file was taken as the destination"
    await pilot.press("s")
    assert await settle(pilot, lambda: (apks / "com.target.app-base.apk").exists()), \
        sorted(pt.name for pt in apks.iterdir())
    assert (apks / "com.target.app-split_config.arm64.apk").exists(), \
        sorted(pt.name for pt in apks.iterdir())
    assert b.local_dir == str(apks), b.local_dir      # the browser reopens where it was

    # If the file already exists, saving asks for overwrite confirmation
    app.action_save_app()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    await pilot.press("s")
    assert await on_screen(pilot, app, moabile.ConfirmScreen)
    await pilot.press("n")
    assert await settle(pilot, lambda: "export cancelled" in log_text(b)), log_text(b)

    # Export picker PageUp/PageDown/Home/End move the highlighted cursor so
    # arrow keys continue from the scrolled position rather than index 0.
    many_dirs = TMP / "many_dirs"
    for i in range(40):
        (many_dirs / f"dir_{i:02d}").mkdir(parents=True, exist_ok=True)
    saved_dir = b.local_dir
    b.local_dir = str(many_dirs)
    app.action_save_app()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    dir_lv = app.screen.side.query_one(ListView)
    assert isinstance(dir_lv, moabile.NavListView)
    assert await settle(pilot, lambda: len(dir_lv._nodes) == 40 and dir_lv.index == 0), \
        (len(dir_lv._nodes), dir_lv.index)
    await pilot.press("pagedown")
    await pilot.pause()
    assert dir_lv.index is not None and dir_lv.index > 0, dir_lv.index
    after_pgdn = dir_lv.index
    await pilot.press("down")
    await pilot.pause()
    assert dir_lv.index == after_pgdn + 1, (after_pgdn, dir_lv.index)
    await pilot.press("end")
    await pilot.pause()
    assert dir_lv.index == 39, dir_lv.index
    await pilot.press("pageup")
    await pilot.pause()
    assert dir_lv.index < 39, dir_lv.index
    await pilot.press("home")
    await pilot.pause()
    assert dir_lv.index == 0, dir_lv.index
    await pilot.press("escape")
    await settle(pilot, lambda: not isinstance(app.screen, moabile.ScriptScreen))
    b.local_dir = saved_dir
    shutil.rmtree(many_dirs, ignore_errors=True)
    print("PASS apks are installed from and saved to a host directory")


async def phase_streams(app, pilot) -> None:
    """log streams and the text that goes through them."""
    a, b = app.panels

    b.start_stream("huge", "python3", "-c", "print('y' * 200000); print('after the long line')")
    # The line after it, and nothing about the line itself: 200k characters
    # wrap into thousands of rows, more than the log keeps, so how much of it
    # is still there is the log's business — the same reasoning the flood
    # below is checked by. What is being tested is that a line larger than the
    # reader's own 64 KiB chunk did not take the stream down with it.
    assert await settle(pilot, lambda: "after the long line" in stream_text(b, "huge"), tries=200), \
        "stream died"
    print("PASS a stream line larger than the read buffer is handled")

    # A flood, and a line with no newline in sight. logcat outruns the display,
    # so the reader coalesces and caps: neither may take the app down, and the
    # end of the flood has to arrive.
    b.start_stream("flood", "python3", "-c",
                   "import sys\n"
                   "for i in range(4000): print(f'line {i}')\n"
                   "sys.stdout.write('z' * 1_500_000)\n"
                   "sys.stdout.flush()\n"
                   "print()\nprint('end of the flood')")
    # That the end arrives is the whole property: the reader coalesced four
    # thousand lines and cut a line with no end to it loose, and the panel is
    # still reading. What scrolled off the log on the way is the log's business.
    assert await settle(pilot, lambda: "end of the flood" in stream_text(b, "flood"), tries=400), \
        "the flood"
    print("PASS a flooding stream is capped rather than growing without end")

    # Any logcat line containing "[/]" used to be parsed as Rich markup and
    # took the whole app down with a MarkupError from inside the worker.
    # On an empty log, and with the two streams above stopped first: the
    # flood's last line is a megabyte and a half still on its way through the
    # reader, and it lands in the middle of whatever is checked next unless it
    # is waited out — the clear alone raced it.
    b.stop_stream("huge")
    b.stop_stream("flood")
    await pilot.pause(0.5)                       # their last flush lands
    b.query_one(f"#log-{b.uid}", RichLog).clear()
    b.write("literal [/] from a device")
    b.start_stream("probe", "sh", "-c", r"printf 'D/App( 12): state=[/]\nE/Auth: token=[bold]\n'")
    assert await settle(pilot, lambda: "state=[/]" in stream_text(b, "probe")), \
        stream_text(b, "probe")
    assert "token=[bold]" in stream_text(b, "probe"), stream_text(b, "probe")
    assert "literal [/] from a device" in log_text(b), log_text(b)[-200:]
    b.stop_stream("probe")
    await pilot.pause()
    print("PASS raw output with markup characters is logged, not parsed")

    # Asked for twice before the first has spawned. The spawn is a worker, so
    # the second used to start a stream of its own and overwrite the handle on
    # the first — which then ran on with nothing left to stop it.
    twice = TMP / "twice"
    b.start_stream("twice", "sh", "-c", f"echo x >> {twice}; sleep 30")
    b.start_stream("twice", "sh", "-c", f"echo x >> {twice}; sleep 30")
    assert await settle(pilot, lambda: "twice" in b.streams), b.streams
    await pilot.pause(0.3)
    assert twice.read_text() == "x\n", twice.read_text()
    assert b.stop_stream("twice"), "the stream that did start cannot be stopped"
    assert not b.stop_stream("twice"), "a second stream was left running"
    print("PASS a stream asked for twice before it is up starts once")

    b.focus()
    await pilot.pause()
    await pilot.press("k")
    assert log_text(b) == "", log_text(b)
    assert log_text(a) != "", "k emptied the wrong panel"
    print("PASS k clears the active panel's log")

    # / is hidden from key bar until a log stream pane is open, then focuses
    # the live filter inside that StreamPane alongside tool tabs.
    assert app.check_action("filter_logs", ()) is False
    assert "slash" not in [k.key for k in app.query(FooterKey)]
    b.write("top panel command note")
    b.start_tool(["sh", "-c", "echo tool_beside_log; sleep 20"], "tool-beside-log")
    assert await settle(pilot, lambda: "tool_beside_log" in term_text(b)), term_text(b)
    await pilot.press("f8")
    await pilot.pause()
    await pilot.press("l")
    await confirm(pilot, app, "n")
    assert await settle(pilot, lambda: "logcat" in b.stream_panes), b.stream_panes
    sp = b.stream_panes["logcat"]
    await pilot.pause()
    assert app.check_action("filter_logs", ()) is True
    assert "slash" in [k.key for k in app.query(FooterKey)]

    # Both TerminalPane and StreamPane live as tabs; f6/f7 and clicks switch.
    tabs = list(b.query(moabile.ToolTab))
    assert len(tabs) == 2 and "logcat" in str(tabs[-1].render()), [str(t.render()) for t in tabs]
    sp.append_lines(["line one hello", "line two error occurred", "LINE THREE ERROR"])
    assert "line one hello" in stream_text(b, "logcat")

    # Divider drag resizes StreamPane cleanly
    sp.on_mouse_move(events.MouseMove(
        sp, x=2, y=0, delta_x=0, delta_y=0, button=0,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=sp.region.y,
    ))
    assert sp.has_class("-hover-divider")
    sp.on_leave()
    assert not sp.has_class("-hover-divider")
    sp.on_mouse_down(events.MouseDown(
        sp, x=2, y=0, delta_x=0, delta_y=0, button=1,
        shift=False, meta=False, ctrl=False, screen_x=2, screen_y=sp.region.y,
    ))
    sp.on_mouse_move(events.MouseMove(
        sp, x=2, y=-2, delta_x=0, delta_y=0, button=1,
        ctrl=False, meta=False, shift=False, screen_x=2, screen_y=max(1, sp.region.y - 2),
    ))
    sp.on_mouse_up(events.MouseUp(
        sp, x=2, y=-2, delta_x=0, delta_y=0, button=1,
        shift=False, meta=False, ctrl=False, screen_x=2, screen_y=max(1, sp.region.y - 2),
    ))
    assert not sp._resizing

    # Switch to tool tab via f6, focus top panel log, press / -> switches to StreamPane filter
    await pilot.press("f6")
    await pilot.pause()
    assert b.active_pane is b.term
    b.focus()
    await pilot.pause()
    app.on_key(events.Key("ctrl+c", "ctrl+c"))
    await pilot.press("slash")
    await pilot.pause()
    assert b.active_pane is sp and isinstance(b.term, moabile.TerminalPane)
    assert app.focused is sp.filter_input
    sp.filter_input.value = "error"
    await pilot.pause()
    assert "line two error occurred" in stream_text(b, "logcat")
    assert "LINE THREE ERROR" in stream_text(b, "logcat")
    assert "line one hello" not in stream_text(b, "logcat")
    assert "2/" in str(sp.query_one(".stream-filter-count", Static).render())
    sp.append_lines(["live error hit"])
    assert "3/" in str(sp.query_one(".stream-filter-count", Static).render())
    await pilot.press("enter")
    await pilot.pause()
    assert app.filter_history == ["error"]
    assert app.focused is sp.log_view

    # History up/down with draft & escape inside StreamPane filter bar
    await pilot.press("slash")
    await pilot.pause()
    sp.filter_input.value = "partial"
    await pilot.press("up")
    await pilot.pause()
    assert sp.filter_input.value == "error"
    await pilot.press("down")
    await pilot.pause()
    assert sp.filter_input.value == "partial"
    sp.filter_input.value = ""
    await pilot.pause()
    assert "line one hello" in stream_text(b, "logcat")
    await pilot.press("escape")
    await pilot.pause()
    assert app.focused is sp.log_view

    # Ctrl+Shift+C copies filtered stream text, k clears only StreamPane, middle-click closes tab
    saved_cb_sp = app._clipboard
    app.on_key(events.Key("ctrl+shift+c", "ctrl+shift+c"))
    assert "line two error occurred" in app._clipboard
    app._clipboard = saved_cb_sp
    sp.log_view.selection_start = (0, 0)
    sp.log_view.selection_end = (4, 0)
    app.on_key(events.Key("ctrl+c", "ctrl+c"))
    assert len(app._clipboard) > 0
    sp.log_view.selection_start = (0, 0)
    sp.log_view.selection_end = (4, 0)
    app.on_key(events.Key("escape", "escape"))
    assert not sp.log_view.has_selection
    app._clipboard = saved_cb_sp
    await pilot.press("k")
    await pilot.pause()
    assert stream_text(b, "logcat") == ""
    assert "top panel command note" in log_text(b)

    # Sidebar #filter Input focus disables actions as before
    pkg_input = app.query_one("#filter", Input)
    pkg_input.focus()
    await pilot.pause()
    assert app.check_action("filter_logs", ()) is False
    assert app.check_action("quit", ()) is False
    assert app.query_one("#barkey-b").display is False
    assert app.query_one("#barkey-h").display is False
    b.focus()
    await pilot.pause()
    assert app.query_one("#barkey-b").display is True
    assert app.query_one("#barkey-h").display is True
    assert app.check_action("quit", ()) is not False

    # Close logcat via middle click on tab, then stop tool tab
    log_tab = next(t for t in b.query(moabile.ToolTab) if t.pane is sp)
    log_tab.on_mouse_down(events.MouseDown(
        log_tab, x=1, y=0, delta_x=0, delta_y=0, button=2,
        shift=False, meta=False, ctrl=False,
    ))
    assert await settle(pilot, lambda: "logcat" not in b.streams and sp not in b.panes)
    b.term.stop()
    await pilot.pause()
    b.log_filter = ""
    print("PASS / filters log stream inline in tabbed StreamPane")

    # LogPane text selection and copy-on-select across panels with auto-scrolling
    lp = b.query_one(f"#log-{b.uid}", moabile.LogPane)
    rendered_strip = lp.render_line(0)
    assert rendered_strip is not None

    # Test highlight_strip helper directly on edge cases
    from rich.segment import Segment
    raw_strip = moabile.Strip([Segment("test snippet for selection")])
    assert moabile.highlight_strip(raw_strip, 0, 0).text == "test snippet for selection"
    assert moabile.highlight_strip(raw_strip, 5, 2).text == "test snippet for selection"
    assert moabile.highlight_strip(raw_strip, 0, 26).text == "test snippet for selection"
    assert moabile.highlight_strip(raw_strip, 5, 12).text == "test snippet for selection"
    assert moabile.highlight_strip(moabile.Strip.blank(0), 0, 5).text == ""
    short_strip = moabile.Strip([Segment("abc")])
    assert moabile.highlight_strip(short_strip, 5, 8).text == "abc"

    # Selection on LogPane and edge cases
    lp.clear_selection()
    assert lp.selection_bounds is None
    assert lp.get_selected_text() == ""
    empty_lp = moabile.LogPane()
    empty_lp.selection_start = (0, 0)
    empty_lp.selection_end = (5, 0)
    assert empty_lp.get_selected_text() == ""

    # Reverse selection & multi-line rendering on LogPane
    lp.selection_start = (5, 2)
    lp.selection_end = (2, 0)
    assert lp.selection_bounds == (2, 0, 5, 2)

    lp.selection_start = (0, 5)
    lp.selection_end = (5, 5)
    assert lp.render_line(0) is not None

    lp.write("extra line for multi-line extraction\nand another line\n")
    lp.selection_start = (2, 0)
    lp.selection_end = (4, 2)
    assert lp.render_line(0) is not None
    assert lp.render_line(1) is not None
    assert lp.render_line(2) is not None
    assert lp.get_selected_text() != ""
    lp.selection_start = (2, 0)
    lp.selection_end = (1, 999)
    assert lp.get_selected_text() != ""

    lp.selection_start = (0, 0)
    lp.selection_end = (5, 0)
    assert lp.has_selection
    assert lp.selection_bounds == (0, 0, 5, 0)
    hl_strip = lp.render_line(0)
    assert hl_strip is not None
    extracted = lp.get_selected_text()
    assert len(extracted) > 0
    lp._selecting = True
    lp.clear_selection()
    assert not lp.has_selection
    assert not lp._selecting

    # Mouse events when not selecting, and invalid buttons / bounds
    lp._selecting = False
    lp.on_mouse_move(events.MouseMove(lp, x=0, y=0, delta_x=0, delta_y=0, button=1,
                                      ctrl=False, meta=False, shift=False))
    lp.on_mouse_up(events.MouseUp(lp, x=0, y=0, delta_x=0, delta_y=0, button=1,
                                  shift=False, meta=False, ctrl=False))
    lp.on_mouse_down(events.MouseDown(lp, x=0, y=0, delta_x=0, delta_y=0, button=2,
                                      shift=False, meta=False, ctrl=False))
    lp.on_mouse_down(events.MouseDown(lp, x=0, y=-1, delta_x=0, delta_y=0, button=1,
                                      shift=False, meta=False, ctrl=False))
    lp.on_mouse_down(events.MouseDown(lp, x=0, y=lp.size.height + 10, delta_x=0, delta_y=0,
                                      button=1, shift=False, meta=False, ctrl=False))

    # Mouse click with zero span (start == end)
    lp.on_mouse_down(events.MouseDown(lp, x=2, y=0, delta_x=0, delta_y=0, button=1,
                                      shift=False, meta=False, ctrl=False))
    lp.on_mouse_up(events.MouseUp(lp, x=2, y=0, delta_x=0, delta_y=0, button=1,
                                  shift=False, meta=False, ctrl=False))
    assert lp.selection_start is None

    # Mouse events on LogPane: down, drag with scroll up/down, up
    lp.on_mouse_down(events.MouseDown(lp, x=0, y=0, delta_x=0, delta_y=0, button=1,
                                      shift=False, meta=False, ctrl=False))
    assert lp._selecting
    lp.on_mouse_move(events.MouseMove(lp, x=5, y=-2, delta_x=0, delta_y=0, button=1,
                                      ctrl=False, meta=False, shift=False, screen_x=5, screen_y=-2))
    lp.on_mouse_move(events.MouseMove(lp, x=5, y=50, delta_x=0, delta_y=0, button=1,
                                      ctrl=False, meta=False, shift=False, screen_x=5, screen_y=50))
    lp.on_mouse_scroll_up(events.MouseScrollUp(lp, x=5, y=0, delta_x=0, delta_y=0,
                                               button=1, shift=False, meta=False, ctrl=False))
    lp.on_mouse_scroll_down(events.MouseScrollDown(lp, x=5, y=0, delta_x=0, delta_y=0,
                                                   button=1, shift=False, meta=False, ctrl=False))
    lp.on_mouse_up(events.MouseUp(lp, x=8, y=0, delta_x=0, delta_y=0, button=1,
                                  shift=False, meta=False, ctrl=False))
    assert not lp._selecting

    # Escape key clears LogPane selection
    lp.selection_start = (0, 0)
    lp.selection_end = (5, 0)
    lp.on_key(events.Key("escape", "escape"))
    assert not lp.has_selection

    # Responsive layout adjustment test
    app._update_layout_responsiveness()
    orig_w = app.size.width
    app._size = Size(70, 20)
    app._update_layout_responsiveness()
    assert app.query_one("#side", moabile.Vertical).styles.width.value <= 34
    assert app.query_one("#packages", moabile.ListView).styles.max_height.value <= 12
    app._size = Size(orig_w, 24)
    app._update_layout_responsiveness()
    assert app.query_one("#packages", moabile.ListView).styles.max_height.value == 12
    print("PASS log and terminal copy-on-select with auto-scroll and responsive layout")

    # MOABile global text selected event and key shortcuts
    saved_cb = app._clipboard

    # Keys with LogPane selection
    lp.selection_start = (0, 0)
    lp.selection_end = (5, 0)
    app.on_key(events.Key("ctrl+shift+c", "ctrl+shift+c"))
    lp.selection_start = (0, 0)
    lp.selection_end = (5, 0)
    app.on_key(events.Key("ctrl+c", "ctrl+c"))
    lp.selection_start = (0, 0)
    lp.selection_end = (5, 0)
    app.on_key(events.Key("escape", "escape"))
    assert not lp.has_selection

    app.screen.get_selected_text = lambda: "selected panel text"
    app.on_text_selected(events.TextSelected())
    assert app._clipboard == "selected panel text"
    app.on_key(events.Key("ctrl+c", "ctrl+c"))
    assert app._clipboard == "selected panel text"
    app.on_key(events.Key("ctrl+shift+c", "ctrl+shift+c"))
    assert app._clipboard == "selected panel text"
    app.screen.get_selected_text = lambda: None
    app.on_key(events.Key("ctrl+shift+c", "ctrl+shift+c"))
    assert "top panel command note" in app._clipboard

    # Escape clears active text selection
    app.screen.get_selected_text = lambda: "active"
    cleared = []
    app.screen.clear_selection = lambda: cleared.append(True)
    app.on_key(events.Key("escape", "escape"))
    assert cleared == [True]
    del app.screen.get_selected_text
    del app.screen.clear_selection
    app._clipboard = saved_cb

    # ScreenStackError handling in check_action, on_key, _update_barkey_visibility
    with patch.object(moabile.MOABile, "focused", new_callable=PropertyMock) as mock_foc:
        mock_foc.side_effect = moabile.ScreenStackError("no screens")
        app.check_action("leave_terminal", ())
        app.on_key(events.Key("ctrl+c", "ctrl+c"))
        app._update_barkey_visibility()

    # logcat is asked for whole or filtered every time it starts: a filter is
    # invisible once the stream is scrolling.
    await pilot.press("l")
    await confirm(pilot, app, "n")                 # everything on the device
    assert await settle(pilot, lambda: "logcat" in b.streams), b.streams
    started = log_text(b).rsplit("$ adb", 1)[-1]
    assert "--pid" not in started, started
    # The stats line says what is running against the device, logcat included.
    assert await settle(pilot, lambda: "logcat ●" in _stats(b)), _stats(b)
    await pilot.press("l")
    assert await settle(pilot, lambda: "logcat" not in b.streams), b.streams
    await pilot.press("l")
    await confirm(pilot, app, "y")                 # only com.target.app, pid 4242
    assert await settle(pilot, lambda: "--pid=4242" in log_text(b)), log_text(b)
    # And says so, with what a pid costs: the app restarting gets a new one.
    assert "filtering on pid 4242" in log_text(b), log_text(b)
    assert "l twice" in log_text(b), log_text(b)
    await pilot.press("l")
    assert await settle(pilot, lambda: "logcat" not in b.streams), b.streams
    assert await settle(pilot, lambda: "logcat ○" in _stats(b)), _stats(b)
    # One line for the end of a stream, not one from the killer and one from
    # the stream itself.
    assert await settle(pilot, lambda: "logcat ended" in log_text(b)), log_text(b)
    assert "logcat stopped" not in log_text(b), log_text(b)
    print("PASS logcat runs whole or filtered to the package, as asked")

    # The filter is the pid, so an app that is not up has none: the question is
    # not asked at all — it used to offer a narrowing it could not apply and
    # hand back the whole device anyway — and the stream is everything, with
    # one line saying why. An app that is not on the device is a different
    # thing to know from one that is simply not up.
    (TMP / "running-emulator-5556").unlink(missing_ok=True)
    await pilot.press("l")
    assert await settle(pilot, lambda: "logcat" in b.streams, tries=200), b.streams
    assert not isinstance(app.screen, moabile.ConfirmScreen), "asked with no pid to answer"
    assert "--pid" not in log_text(b).rsplit("$ adb", 1)[-1], log_text(b)
    assert "no pid for com.target.app" in log_text(b), log_text(b)
    await pilot.press("l")
    assert await settle(pilot, lambda: "logcat" not in b.streams), b.streams

    was_package, b.package = b.package, "com.not.installed"
    await pilot.press("l")
    assert await settle(pilot, lambda: "logcat" in b.streams, tries=200), b.streams
    assert "is not installed on this device" in log_text(b), log_text(b)
    await pilot.press("l")
    assert await settle(pilot, lambda: "logcat" not in b.streams), b.streams
    b.package = was_package
    (TMP / "running-emulator-5556").touch()
    print("PASS with no pid there is no filter to offer, and the log says why")


async def phase_files(app, pilot) -> None:
    """deselecting the app, both filesystems, and the system dump."""
    _, b = app.panels

    b.focus()
    await pilot.pause()
    select(app.query_one("#packages", ListView), "")
    assert await settle(pilot, lambda: b.package is None), b.package
    assert "no app selected" in log_text(b), log_text(b)
    select(app.query_one("#packages", ListView), "com.target.app")
    assert await settle(pilot, lambda: b.package == "com.target.app")
    # The title bar says which panel and package the keys are about.
    assert app.sub_title == "emulator-5556 · com.target.app", app.sub_title
    print("PASS the package can be deselected again")

    await pilot.press("i")
    assert await settle(pilot, lambda: "selinux" in log_text(b)), log_text(b)
    assert "Enforcing" in log_text(b) and "yes — su works" in log_text(b), log_text(b)
    # The same row the ios dump has: whether frida-server is up belongs in a
    # summary of what the device is, and it is the pid, not the table it came
    # out of.
    assert re.search(r"frida\s+(pid \d+|not running)", log_text(b)), log_text(b)
    # And the timezone, which the ios dump gets from lockdownd for nothing: a
    # summary that carries it on one family and not the other is two summaries.
    assert "Europe/Rome" in log_text(b), log_text(b)
    print("PASS i dumps a system summary into the panel")

    await pilot.press("d")
    assert await on_screen(pilot, app, moabile.FilesScreen)
    files = app.screen
    host, device = files.host, files.device
    device_entries = device.query_one(ListView)
    host_entries = host.query_one(ListView)
    assert await settle(pilot, lambda: len(device_entries) == 3), len(device_entries)
    # Directories first, however the device orders them.
    assert [n.value for n in device_entries._nodes] == ["Android/", "Download/", "note.txt"]
    # Two filesystems, side by side: the machine adb runs on and the device.
    assert "host" in str(host.query_one(Static).render()), str(host.query_one(Static).render())
    assert "android" in str(device.query_one(Static).render()) and "emulator-5556" \
        in str(device.query_one(Static).render()), str(device.query_one(Static).render())
    assert await settle(pilot, lambda: device_entries.has_focus), \
        "the device side did not take focus"

    # Typing a path in either column goes there.
    host.query_one(Input).value = str(TMP)
    host.query_one(Input).focus()
    await pilot.press("enter")
    assert await settle(pilot, lambda: host.path == str(TMP) and host_entries.has_focus), host.path
    assert await settle(pilot, lambda: any(n.value == "bin/" for n in host_entries._nodes)), \
        [n.value for n in host_entries._nodes]
    # Both directions are spelled out, with the two directories in them.
    where = str(files.query_one("#where").render())
    assert f"pull android /sdcard → host {TMP}" in where, where
    assert f"push host {TMP} → android /sdcard" in where, where
    print("PASS the browser shows the host and the device side by side")

    select(device_entries, "Download/")
    assert await settle(pilot, lambda: device.path == "/sdcard/Download")
    device_entries.focus()
    await pilot.press("backspace")
    assert await settle(pilot, lambda: device.path == "/sdcard"), device.path
    # backspace moves whichever side has focus, and no other.
    host_entries.focus()
    await pilot.press("backspace")
    assert await settle(pilot, lambda: host.path == str(TMP.parent) and device.path == "/sdcard"), \
        (host.path, device.path)
    host.go(str(TMP))
    assert await settle(pilot, lambda: host.path == str(TMP))

    # In a directory with only one item, it must still be highlighted with the -highlight class
    single_dir = TMP / "single_folder"
    single_dir.mkdir(exist_ok=True)
    (single_dir / "lone_file.txt").write_text("hello")
    host.go(str(single_dir))
    assert await settle(pilot, lambda: host.path == str(single_dir) and len(host_entries._nodes) == 1)
    assert host_entries.children[0].has_class("-highlight"), "single item in directory did not receive -highlight class"
    assert host_entries.highlighted_child is not None
    assert host_entries.highlighted_child.value == "lone_file.txt"
    host.go(str(TMP))
    assert await settle(pilot, lambda: host.path == str(TMP) and any(n.value == "bin/" for n in host_entries._nodes))
    shutil.rmtree(single_dir, ignore_errors=True)
    print("PASS a directory with a single item highlights its lone element")

    # Enter on a device file pulls it to wherever the host side is standing.
    # Refused: the confirmation is not a formality, "n" has to stop it.
    select(device_entries, "note.txt")
    await confirm(pilot, app, "n")
    await pilot.pause(0.2)
    assert not (TMP / "note.txt").exists(), "a refused pull ran anyway"
    select(device_entries, "note.txt")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: (TMP / "note.txt").exists()), log_text(b)
    assert (TMP / "note.txt").read_text().strip() == "pulled-from-/sdcard/note.txt"

    # Pulling a file that already exists on the host asks for overwrite confirmation
    select(device_entries, "note.txt")
    await confirm(pilot, app, "n")
    assert await settle(pilot, lambda: "pull cancelled" in log_text(b)), log_text(b)
    print("PASS enter on a device file pulls it to the host directory")

    # l pulls whatever the cursor is on, a directory included.
    device_entries.index = [n.value for n in device_entries._nodes].index("Download/")
    await pilot.press("l")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: (TMP / "Download").exists()), log_text(b)
    print("PASS l pulls the highlighted directory, not just a file")

    # adb pull cannot read /data/data; on a rooted device it falls back to su.
    files.transfer("pull", "/data/data/com.target.app/prefs.xml")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: (TMP / "prefs.xml").exists()), log_text(b)
    assert (TMP / "prefs.xml").read_text().strip() == "root-only-bytes"
    assert "via su" in log_text(b), log_text(b)

    # p pushes what the host cursor is on into the device directory, and the
    # device side reloads so the file that just landed is visible.
    device.go("/data/data/com.target.app")
    assert await settle(pilot, lambda: device.path == "/data/data/com.target.app")
    host_entries.index = [n.value for n in host_entries._nodes].index("note.txt")
    host_entries.focus()
    (TMP / "edits").write_text("")
    await pilot.press("p")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "moved as root" in log_text(b)), log_text(b)
    log = (TMP / "adb-log").read_text().splitlines()
    pushed = [ln for ln in log if ln.startswith("push ")]
    # adb push is no more root than adb pull is, and the app's own directory is
    # where a is one keypress away: refused where it was aimed, staged where
    # adb can write, moved into place through su. The same three steps the ios
    # side takes through sudo, which is the point — the key does one thing.
    assert pushed[-2] == f"push {TMP}/note.txt /data/data/com.target.app", pushed[-2]
    assert re.fullmatch(
        rf"push {re.escape(str(TMP))}/note\.txt"
        rf" /data/local/tmp/\.moabile-\d+-[0-9a-f]{{8}}",
        pushed[-1],
    ), pushed[-1]
    assert re.search(
        r"su -c 'if \[ -d /data/data/com\.target\.app/note\.txt \]; then .*"
        r" else mv -- /data/local/tmp/\.moabile-\d+-[0-9a-f]{8}"
        r" /data/data/com\.target\.app/note\.txt; fi'",
        (TMP / "edits").read_text(),
    ), (TMP / "edits").read_text()
    # The side that received it lists itself again, so the file is on screen.
    # Not log[-1]: the three-second status poll lands between often enough.
    after = log[max(i for i, line in enumerate(log) if line.startswith("push ")):]
    assert any("ls -pA /data/data/com.target.app" in line for line in after), after
    print("PASS p pushes into the device directory")

    # Renaming and deleting, on whichever side has focus. On the host they are
    # real files, so this is checked on disk, not in the log.
    (TMP / "scratch.txt").write_text("scratch")
    host.reload()
    assert await settle(pilot, lambda: any(n.value == "scratch.txt"
                                          for n in host_entries._nodes)), \
        [n.value for n in host_entries._nodes]
    host_entries.index = [n.value for n in host_entries._nodes].index("scratch.txt")
    host_entries.focus()
    await pilot.press("n")
    assert await on_screen(pilot, app, moabile.AskScreen), app.screen
    app.screen.query_one("#answer", Input).value = "renamed.txt"
    await pilot.press("enter")
    assert await settle(pilot, lambda: (TMP / "renamed.txt").exists()), log_text(b)
    assert not (TMP / "scratch.txt").exists(), "the old name is still there"

    # Renaming to an existing name asks for overwrite confirmation
    (TMP / "dup.txt").write_text("dup")
    host.reload()
    assert await settle(pilot, lambda: any(n.value == "dup.txt" for n in host_entries._nodes))
    host_entries.index = [n.value for n in host_entries._nodes].index("dup.txt")
    host_entries.focus()
    await pilot.press("n")
    assert await on_screen(pilot, app, moabile.AskScreen), app.screen
    app.screen.query_one("#answer", Input).value = "renamed.txt"
    await pilot.press("enter")
    await confirm(pilot, app, "n")
    assert await settle(pilot, lambda: "rename cancelled" in log_text(b)), log_text(b)
    (TMP / "dup.txt").unlink(missing_ok=True)
    host.reload()
    assert await settle(
        pilot,
        lambda: any(n.value == "renamed.txt" for n in host_entries._nodes)
        and not any(n.value == "dup.txt" for n in host_entries._nodes),
    )

    host_entries.index = [n.value for n in host_entries._nodes].index("renamed.txt")
    await pilot.press("d")
    await confirm(pilot, app, "n")               # refused: it stays
    await pilot.pause(0.2)
    assert (TMP / "renamed.txt").exists(), "a refused delete removed it anyway"
    await pilot.press("d")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: not (TMP / "renamed.txt").exists()), log_text(b)
    print("PASS n renames and d deletes on the host side")

    # On the device the same two keys go out as shell commands, through su.
    device_entries.focus()
    device_entries.index = [n.value for n in device_entries._nodes].index("note.txt")
    await pilot.press("n")
    assert await on_screen(pilot, app, moabile.AskScreen), app.screen
    app.screen.query_one("#answer", Input).value = "note.bak"
    await pilot.press("enter")
    assert await settle(pilot, lambda: (TMP / "edits").exists() and
                        "mv" in (TMP / "edits").read_text(), tries=200), "no mv reached the device"
    edits = (TMP / "edits").read_text()
    assert "su -c 'mv /data/data/com.target.app/note.txt" in edits, edits
    # Focus comes back where it was, or the next key does nothing at all.
    assert await settle(pilot, lambda: device_entries.has_focus), app.screen.focused
    assert "/data/data/com.target.app/note.bak" in edits, edits

    # Renaming to an existing name on device asks for overwrite confirmation
    (TMP / "edits").write_text("")
    device_entries.focus()
    device_entries.index = [n.value for n in device_entries._nodes].index("note.txt")
    await pilot.press("n")
    assert await on_screen(pilot, app, moabile.AskScreen), app.screen
    app.screen.query_one("#answer", Input).value = "existing.txt"
    await pilot.press("enter")
    assert await on_screen(pilot, app, moabile.ConfirmScreen)
    await pilot.press("n")
    assert await settle(pilot, lambda: "rename cancelled" in log_text(b)), log_text(b)

    device_entries.index = [n.value for n in device_entries._nodes].index("note.txt")
    # A rename is a name and never a path: the host side is refused by Path
    # itself, and the device side would have moved the file out of the
    # directory the question named.
    (TMP / "edits").write_text("")
    await pilot.press("n")
    assert await on_screen(pilot, app, moabile.AskScreen), app.screen
    app.screen.query_one("#answer", Input).value = "../note.bak"
    await pilot.press("enter")
    await pilot.pause(0.3)
    assert "mv" not in (TMP / "edits").read_text(), (TMP / "edits").read_text()
    print("PASS a rename with a path in it is refused, on both sides")

    # Only what this delete sends. The file collects every edit anything makes
    # to the device, and p — taking frida-server off it — uses rm -rf for a
    # directory quite legitimately, so the check below has to be about this
    # keypress rather than about the whole run.
    (TMP / "edits").write_text("")
    await pilot.press("d")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "rm -f" in (TMP / "edits").read_text(), tries=200), \
        (TMP / "edits").read_text()
    # Quoted as one word: adb joins what it is given and the shell on the
    # device parses it again, so `rm -f 'my file'` unquoted reached su as three
    # arguments — a delete of whatever else was named.
    assert "su -c 'rm -f /data/data/com.target.app/note.txt'" in (TMP / "edits").read_text()
    assert "rm -rf" not in (TMP / "edits").read_text(), "recursive delete is back"
    # A name with a space in it is where that mattered: shlex.split does to the
    # line what the device's shell does to it, and su has to come out of that
    # holding one argument — the whole script — not three.
    (TMP / "edits").write_text("")
    await b.run(f"rm -f {shlex.quote('/sdcard/my file.txt')}")
    line = (TMP / "edits").read_text().strip()
    assert shlex.split(line)[1:] == ["su", "-c", "rm -f '/sdcard/my file.txt'"], line
    print("PASS n and d reach the device as mv and rm, through su, whole")

    # MASTG-TECH-0008: the internal data directory, which is where the
    # databases and the shared_prefs are and which sits behind root.
    files.device.go("/sdcard")
    assert await settle(pilot, lambda: files.device.path == "/sdcard"), files.device.path
    await pilot.press("a")
    assert await settle(pilot, lambda: files.device.path == "/data/data/com.target.app",
                        tries=200), files.device.path
    assert "ls -pA /data/data/com.target.app" in (TMP / "adb-log").read_text(), \
        "the data directory was never listed"
    print("PASS a jumps the device side to the app's own data directory")

    # And back out of it, which is otherwise four levels of backspace: the data
    # directory and everything else worth reaching are deep, and the column has
    # no path to type over that anybody remembers.
    await pilot.press("h")
    assert await settle(pilot, lambda: files.device.path == b.home_dir), files.device.path
    # h is the help key everywhere else, and the modal is what decides that.
    assert isinstance(app.screen, moabile.FilesScreen), "h opened help over the browser"
    print("PASS h takes the device side back to where it opened")
    await pilot.press("a")                       # and back, for what follows
    assert await settle(pilot, lambda: files.device.path == "/data/data/com.target.app",
                        tries=200), files.device.path

    # A directory is not something these two keys touch: no prompt, no adb.
    edits_before = (TMP / "edits").read_text()
    device_entries.index = [n.value for n in device_entries._nodes].index("Download/")
    for key in ("d", "n"):
        await pilot.press(key)
        await pilot.pause(0.2)
        assert isinstance(app.screen, moabile.FilesScreen), f"{key} opened a screen on a directory"
    assert (TMP / "edits").read_text() == edits_before, (TMP / "edits").read_text()
    # Same on the host: the directory is still there afterwards.
    (TMP / "keepme").mkdir(exist_ok=True)
    host.reload()
    assert await settle(pilot, lambda: any(n.value == "keepme/" for n in host_entries._nodes)), \
        [n.value for n in host_entries._nodes]
    host_entries.focus()
    host_entries.index = [n.value for n in host_entries._nodes].index("keepme/")
    await pilot.press("d")
    await pilot.pause(0.2)
    assert (TMP / "keepme").is_dir(), "a directory was deleted"
    assert isinstance(app.screen, moabile.FilesScreen), "d prompted for a directory"
    device_entries.focus()
    print("PASS directories cannot be renamed or deleted, only files")

    await pilot.press("escape")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FilesScreen))
    assert (b.remote_dir, b.local_dir) == ("/data/data/com.target.app", str(TMP)), \
        (b.remote_dir, b.local_dir)
    print("PASS both paths are remembered")


async def phase_resilience(app, pilot) -> None:
    """staying responsive while the device is slow."""
    _, b = app.panels

    b.focus()
    await pilot.pause()
    (TMP / "slow").touch()
    try:
        # The timer keeps firing while adb is slow, and the overlapping polls
        # used to pile up until the interface stopped responding altogether.
        app._ticking = True
        before = (TMP / "adb-log").read_text().count("@batt")
        app.tick()
        await pilot.pause(0.3)
        assert (TMP / "adb-log").read_text().count("@batt") == before, \
            "a status poll ran while one was already in flight"
        app._ticking = False
        print("PASS overlapping status polls are skipped, not queued")

        # A poll waiting on a slow device must not stall the interface: keys
        # that touch nothing but the screen still have to answer at once.
        app.tick()
        await pilot.pause(0.05)
        began = time.monotonic()
        await pilot.press("k")
        assert log_text(b) == "", "k did not reach the panel while adb was busy"
        elapsed = time.monotonic() - began
        assert elapsed < 2, f"the interface waited for adb ({elapsed:.2f}s)"
        print("PASS a slow device call does not block the interface")
    finally:
        (TMP / "slow").unlink()
        app._ticking = False

    # frida-server stopped is not a device that stopped answering. The poll is
    # one batch, a shell exits with the status of the last command in it, and
    # that command is pgrep — or pidof, with an app selected — each of which
    # exits 1 when it matches nothing. Reading the poll's own readings, and not
    # that status, is what tells the two apart.
    was = [f for f in (TMP / "frida-up", TMP / f"running-{b.serial}") if f.exists()]
    for f in was:                                # as if f had just stopped it
        f.unlink()
    saved, b.package = b.package, ""
    try:
        now = await b.stats()                    # the batch ends in pgrep
        assert (now["batt"], now["frida"]) == ("87", ""), now
        assert "stats unavailable" not in log_text(b), log_text(b)
        b.package = saved
        now = await b.stats()                    # and in pidof, with an app
        assert now["batt"] == "87", now
        assert "stats unavailable" not in log_text(b), log_text(b)
    finally:
        b.package = saved
        for f in was:
            f.touch()
    print("PASS a stopped frida-server is not reported as a device gone quiet")

    # A device that stops answering: three ? and no reason is the hardest thing
    # in here to tell apart, so each of the three reads says why — once, the
    # way the ios side has always done it.
    (TMP / "nostats").touch()
    now = await b.stats()
    assert (now["batt"], now["load"], now["mem"]) == ("?", "?", "?"), now
    assert log_text(b).count("stats unavailable") == 1, log_text(b)
    await b.stats()
    assert log_text(b).count("stats unavailable") == 1, "said twice"
    (TMP / "nostats").unlink()
    now = await b.stats()
    assert now["batt"] == "87", now
    (TMP / "nostats").touch()                    # and again after it has worked
    await b.stats()
    assert log_text(b).count("stats unavailable") == 2, log_text(b)
    (TMP / "nostats").unlink()

    (TMP / "noprops").touch()
    await b.describe()
    assert not b.props, b.props
    assert "stopped answering adb" in log_text(b), log_text(b)
    (TMP / "noprops").unlink()
    await b.describe()                           # answering again
    assert b.props.get("ro.product.model"), b.props

    (TMP / "nopkgs").touch()
    await b.load_packages()
    assert b.packages == [], b.packages
    assert "no apps listed" in log_text(b), log_text(b)
    (TMP / "nopkgs").unlink()
    await b.load_packages()
    assert "com.target.app" in b.packages, b.packages
    print("PASS a device that stops answering says so, once, on every reading")

    # What the device calls an app becomes a path on this machine the moment e
    # saves the apk under it, so an identifier that is a path is not one this
    # takes. Nor is an entry in the file browser: enter, d and n would work on
    # something the column never showed.
    (TMP / "hostile-pkg").touch()
    await b.load_packages()
    assert all(moabile.is_package(name) for name in b.packages), b.packages
    assert "com.target.app" in b.packages, b.packages
    (TMP / "hostile-pkg").unlink()
    (TMP / "hostile-ls").touch()
    try:
        b.focus()
        await pilot.pause()
        await pilot.press("d")
        assert await on_screen(pilot, app, moabile.FilesScreen)
        entries = app.screen.device.query_one(ListView)
        assert await settle(pilot, lambda: len(entries) == 3), [n.value for n in entries._nodes]
        assert [n.value for n in entries._nodes] == ["Android/", "Download/", "note.txt"], \
            [n.value for n in entries._nodes]
        await pilot.press("escape")
        assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FilesScreen))
    finally:
        (TMP / "hostile-ls").unlink()
    await b.load_packages()
    print("PASS a path where the device was asked for a name is dropped, not acted on")

    # A notification is parsed as markup by default, and half of what goes into
    # one is device output. A "[/]" in a line off the device was a MarkupError
    # raised inside the toast's own render — and an exception there takes the
    # whole app down, with no panel left to write it to. The same trap the log
    # and every Static.update() in here were already built for. Widget.notify
    # passes its own markup=True down, so the app is where it has to go.
    hostile = "adb: error: failed to copy [/] [bold]"
    try:
        Content.from_markup(hostile)
        raise AssertionError("markup this shape is what used to crash the toast")
    except MarkupError:
        pass
    app.clear_notifications()
    b.fail(hostile)
    await pilot.pause()
    queued = list(app._notifications)
    assert queued, "the failure never reached a notification"
    assert all(note.markup is False for note in queued), queued
    assert any(hostile in note.message for note in queued), queued
    assert hostile in log_text(b), log_text(b)
    app.clear_notifications()
    print("PASS a device line that is not markup cannot crash a notification")


async def phase_frida_server(app, pilot) -> None:
    """installing, starting, reusing and stopping frida-server."""
    _, b = app.panels

    # Nothing about the run is written down: no file to leave behind, and
    # nothing to say afterwards which app on which phone was being poked at.
    assert not list(Path(TMP).glob("*.json")), list(Path(TMP).glob("*.json"))
    assert b.frida_args and "--codeshare" in b.frida_args, b.frida_args
    print("PASS what a panel is pointed at lives in the panel, not on disk")

    # `pgrep -f frida-server` matches the very `sh -c` adb wraps it in, so the
    # status was stuck on "on" whether or not a server was running.
    log = (TMP / "adb-log").read_text()
    assert "[f]rida-server" in log, "the self-matching pgrep pattern is back"
    assert "pgrep -f frida-server" not in log, "unbracketed pattern still issued"
    # And a device that cannot find pgrep at all answers "sh: 1: pgrep: not
    # found" — a digit in a line, which used to be read as frida on pid 1.
    (TMP / "nopgrep").touch()
    now = await b.stats()
    assert now["frida"] == "", now
    (TMP / "nopgrep").unlink()
    print("PASS frida status uses a pattern that cannot match its own shell")

    # Nowhere to cache is a line in the panel, not the app going down: CACHE
    # comes off XDG_CACHE_HOME or HOME, and an OSError raised inside a worker
    # takes every panel's record of the work with it.
    kept_cache, blocked = moabile.CACHE, TMP / "blocked-cache"
    blocked.write_text("a file where the cache directory would go")
    moabile.CACHE = blocked / "moabile"
    try:
        await b.prune_cache("16.5.9")        # must not raise
    finally:
        moabile.CACHE = kept_cache
        blocked.unlink()
    print("PASS a cache directory that cannot be made is not a crash")

    cached = moabile.CACHE / "frida-server-16.5.9-android-arm64"
    assert moabile.CACHE == TMP / ".cache" / "moabile", moabile.CACHE
    (TMP / "frida-up").unlink(missing_ok=True)
    cached.unlink(missing_ok=True)
    b.focus()
    await pilot.pause()
    await b.refresh_stats()
    assert "9001" not in _stats(b), _stats(b)

    await pilot.press("f")               # off -> prompt for install
    assert await on_screen(pilot, app, moabile.ConfirmScreen, tries=200), app.screen
    await pilot.press("n")               # cancel
    assert await settle(pilot, lambda: not (TMP / "frida-up").exists(), tries=200), log_text(b)
    assert "is up, pid 9001" not in log_text(b)

    await pilot.press("f")               # off -> prompt for install
    assert await on_screen(pilot, app, moabile.ConfirmScreen, tries=200), app.screen
    await pilot.press("y")               # install client version
    assert await settle(pilot, lambda: "is up, pid 9001" in log_text(b), tries=200), log_text(b)
    install = log_text(b)
    assert str(cached) in install and "/data/local/tmp/frida-server" in install, install
    assert "chmod   755 /data/local/tmp/frida-server" in install, install
    assert "nohup /data/local/tmp/frida-server" in install, install
    assert cached.stat().st_size > moabile.MIN_SERVER_BYTES, cached.stat().st_size
    assert cached.read_bytes().startswith(b"FAKE-FRIDA-SERVER-PAYLOAD"), "not cached"
    await b.refresh_stats()
    assert "frida ● 9001" in _stats(b), _stats(b)
    print("PASS f installs and starts frida-server, naming every path")

    await pilot.press("f")               # on -> stop
    assert await settle(pilot, lambda: "frida-server stopped" in log_text(b),
                        tries=200), log_text(b)
    assert not (TMP / "frida-up").exists(), "server was not killed"
    await b.refresh_stats()
    assert "9001" not in _stats(b), _stats(b)
    print("PASS f is a toggle: pressing it again stops the server")

    # A server already at /data/local/tmp must not be replaced without asking:
    # it can be the same build, or one someone put there on purpose.
    (TMP / "server-there").touch()
    await pilot.press("f")
    assert await on_screen(pilot, app, moabile.ConfirmScreen, tries=200), app.screen
    await pilot.press("n")               # keep what is already there
    assert await settle(pilot, lambda: "already on the device is up, pid 9001" in log_text(b),
                        tries=200), log_text(b)
    pushes = (TMP / "adb-log").read_text().count("push ")
    print("PASS an existing frida-server is started, not overwritten behind your back")

    await pilot.press("f")               # stop it again
    assert await settle(pilot, lambda: not (TMP / "frida-up").exists(), tries=200), log_text(b)
    await pilot.press("f")
    assert await on_screen(pilot, app, moabile.ConfirmScreen, tries=200), app.screen
    await pilot.press("y")               # replace it after all
    assert await settle(pilot, lambda: (TMP / "adb-log").read_text().count("push ") > pushes,
                        tries=200), log_text(b)
    assert await settle(pilot, lambda: "is up, pid 9001" in log_text(b), tries=200), log_text(b)
    assert "purge   /data/local/tmp/frida-server" in log_text(b), log_text(b)
    (TMP / "server-there").unlink()
    await pilot.press("f")               # leave it stopped for what follows
    assert await settle(pilot, lambda: not (TMP / "frida-up").exists(), tries=200), log_text(b)
    print("PASS y replaces the server on the device, n starts what is there")

    # c on ConfirmScreen prompts for a custom version and installs it
    (TMP / "server-there").touch()
    await pilot.press("f")
    assert await on_screen(pilot, app, moabile.ConfirmScreen, tries=200), app.screen
    await pilot.press("c")
    assert await on_screen(pilot, app, moabile.AskScreen, tries=200), app.screen
    app.screen.query_one("#answer", Input).value = "16.5.9"
    await pilot.press("enter")
    assert await settle(pilot, lambda: "frida-server 16.5.9 (arm64) is up" in log_text(b), tries=200), log_text(b)
    (TMP / "server-there").unlink(missing_ok=True)
    await pilot.press("f")               # stop it
    assert await settle(pilot, lambda: not (TMP / "frida-up").exists(), tries=200), log_text(b)
    print("PASS c allows installing a specific custom frida-server version")

    # A truncated download is an error page or a cut connection, never a
    # server; pushing it would fail obscurely on the device instead.
    cached.unlink(missing_ok=True)
    (TMP / "tiny").touch()
    await pilot.press("f")
    await confirm(pilot, app, "y")
    assert await settle(pilot, lambda: "download failed" in log_text(b), tries=200), log_text(b)
    assert not cached.exists(), "a truncated download was kept"
    (TMP / "tiny").unlink()
    print("PASS a truncated frida-server download is rejected, not cached")

    # One version's worth of cache: a build for a frida that has since been
    # upgraded past will never be pushed again, and each is tens of megabytes.
    stale = moabile.CACHE / "frida-server-16.0.1-android-arm64"
    stale.write_bytes(b"an older server")
    await pilot.press("f")
    await confirm(pilot, app, "y")
    assert await settle(pilot, lambda: cached.exists(), tries=200), log_text(b)
    assert not stale.exists(), "an old frida-server was left in the cache"
    print("PASS the frida-server cache keeps one version, not every version")

    # p is stop plus delete: nothing of ours is left at /data/local/tmp, socket
    # directory included, and n leaves the device exactly as it was.
    assert await settle(pilot, lambda: (TMP / "frida-up").exists(), tries=200), log_text(b)
    (TMP / "edits").write_text("")
    await pilot.press("p")
    await confirm(pilot, app, "n")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.ConfirmScreen)), \
        app.screen
    assert (TMP / "frida-up").exists(), "n took the server down anyway"
    assert "rm -rf" not in (TMP / "edits").read_text(), (TMP / "edits").read_text()
    await pilot.press("p")
    await confirm(pilot, app, "y")
    assert await settle(pilot, lambda: "removed" in log_text(b), tries=200), log_text(b)
    assert not (TMP / "frida-up").exists(), "p left the server running"
    edits = (TMP / "edits").read_text()
    assert "/data/local/tmp/frida-server" in edits and "re.frida.server" in edits, edits
    print("PASS p stops frida-server and takes it off the device")


async def phase_ios(app, pilot) -> None:
    """the jailbroken iPhone: usbmux for the device, ssh for everything inside.

    Runs last of the device phases and cleans up after itself, so the two
    android panels the phases before it work on are still the only ones open.
    """
    (TMP / "ios").touch()
    await app.refresh_devices()
    assert await settle(pilot, lambda: IOS_UDID in app.serials), app.serials
    assert app.kinds[IOS_UDID] == "ios", app.kinds
    # A udid is forty characters and the sidebar is thirty-four wide, so the
    # row shows the ends of it rather than wrapping onto a second line.
    rows = [str(node.query_one(Label).render())
            for node in app.query_one("#devices", ListView)._nodes]
    assert any("0000803000…BBCC" in row for row in rows), rows

    await app.toggle_panel(IOS_UDID)
    ios = app.panel(IOS_UDID)
    assert isinstance(ios, moabile.IosPanel), type(ios)
    assert await settle(pilot, lambda: ios.props.get("ProductType") == "iPhone14,2",
                        tries=300), ios.props
    # The device name carries "[/]", the same trap as an android model name.
    assert ios.props["DeviceName"] == "Test iPhone [/] [bold]", ios.props["DeviceName"]
    # The log and the screen with it: "root: False" on its own says nothing
    # about which of the tunnel, the master and sudo did not answer, and a
    # modal still up waiting for a password looks exactly the same from here.
    assert ios.root and ios.jb == "", (ios.root, ios.jb, app.screen, log_text(ios)[-400:])
    assert ios.ssh_port == moabile.IOS_SSH_PORT, \
        f"{ios.ssh_port}: is a second copy of this suite running," \
        f" or something else holding port {moabile.IOS_SSH_PORT}?"
    assert f"2222:22 -u {IOS_UDID}" in (TMP / "iproxy-log").read_text(), "no usb tunnel"
    assert "ssh: root" in log_text(ios), log_text(ios)
    # And the same cut in the panel border and in the file browser's heading:
    # it was sixteen characters off the front there and twelve here, which on a
    # udid is the half that is the same on every iPhone of that model.
    assert ios.border_title is not None and ios.border_title.startswith("0000803000…BBCC"), ios.border_title
    print("PASS an iphone is found over usbmux and answers over the tunnel")

    # Until the trust dialog is accepted, lockdownd answers nothing — which is
    # a dialog on the phone, not a fault here, and worth saying as much.
    (TMP / "ios-untrusted").touch()
    await ios.describe()
    assert not ios.props, ios.props
    assert "accept the trust dialog" in log_text(ios), log_text(ios)
    (TMP / "ios-untrusted").unlink()
    await ios.describe()                         # trusted again
    assert ios.props.get("ProductType") == "iPhone14,2", ios.props
    print("PASS a phone that has not been trusted is told to accept the dialog")

    await ios.refresh_stats()
    stats = _stats(ios)
    # battery over usbmux, the rest down the one multiplexed ssh connection.
    assert "77%" in stats and "192.168.1.77" in stats and "0.55" in stats, stats
    assert "3.2/4.3 GB" in stats, stats          # hw.memsize minus the free pages
    assert "syslog" in stats and "ioscpy" in stats, stats
    assert "pid" in stats, stats
    # A pid is the first field of a line. Any digit anywhere used to do, and a
    # shell with no ps answered "sh: 1: ps: not found" — reported as pid 1.
    (TMP / "ios-noprocps").touch()
    assert (await ios.frida_pid()) is None, await ios.frida_pid()
    now = await ios.stats()
    assert now["frida"] == "", now
    (TMP / "ios-noprocps").unlink()
    print("PASS a shell that cannot find ps is not mistaken for frida on pid 1")

    # Reading the load, the memory and the address needs nothing mobile does
    # not already have, and those are what the poll asks for every three
    # seconds: no sudo, so a phone without it still fills the stats line.
    (TMP / "ssh-log").write_text("")
    now = await ios.stats()
    assert (now["load"], now["ip"]) == ("0.55", "192.168.1.77"), now
    assert "sudo" not in (TMP / "ssh-log").read_text(), (TMP / "ssh-log").read_text()
    print("PASS the stats poll reads without asking for root")

    # sysctl, vm_stat and ifconfig live under /usr/sbin and /var/jb, which a
    # non-interactive ssh does not always have on its PATH — and when they are
    # not found the line said ? three times with nothing to say why.
    app._ticking = True
    (TMP / "ssh-log").write_text("")
    await ios.stats()
    assert "/var/jb/usr/sbin" in (TMP / "ssh-log").read_text(), "no PATH for the phone's tools"
    (TMP / "ios-nopath").touch()
    now = await ios.stats()
    assert (now["load"], now["mem"], now["ip"]) == ("?", "?", "?"), now
    stats_said = log_text(ios).count("stats unavailable")
    assert stats_said == 1 and "sysctl: not found" in log_text(ios), log_text(ios)
    await ios.stats()               # every three seconds, so it is said once
    assert log_text(ios).count("stats unavailable") == 1, log_text(ios)
    (TMP / "ios-nopath").unlink()
    now = await ios.stats()
    assert (now["load"], now["ip"]) == ("0.55", "192.168.1.77"), now
    (TMP / "ios-nopath").touch()    # and again after it has worked since
    await ios.stats()
    assert log_text(ios).count("stats unavailable") == 2, log_text(ios)
    (TMP / "ios-nopath").unlink()
    print("PASS stats that cannot be read say why, once, instead of three ?")

    # ipconfig is on no jailbreak worth counting on, so the address comes off
    # ifconfig — a tab-indented line, among inet6 addresses that are not it.
    (TMP / "ios-ifconfig").touch()
    now = await ios.stats()
    assert now["ip"] == "10.0.0.5", now
    assert "ifconfig -a" in (TMP / "ssh-log").read_text(), "no ifconfig fallback"
    (TMP / "ios-ifconfig").unlink()
    # scutil is the third try, for a phone that has neither of the other two.
    (TMP / "ios-scutil").touch()
    now = await ios.stats()
    assert now["ip"] == "10.1.2.3", now
    assert "scutil --nwi" in (TMP / "ssh-log").read_text(), "no scutil fallback"
    (TMP / "ios-scutil").unlink()
    # With wifi off there is no address to read, and down the usb tunnel there
    # is none to have: the row says how the phone is plugged in instead, and
    # nothing is logged — there is nothing there to fix.
    (TMP / "ios-noip").touch()
    now = await ios.stats()
    assert now["ip"] == "usb" and now["load"] == "0.55", now
    assert "no address" not in log_text(ios), log_text(ios)
    (TMP / "ios-noip").unlink()
    # A phone with none of those commands is answered from this machine's arp
    # table instead, by the wifi MAC lockdownd hands out over usbmux.
    (TMP / "ios-noipcmd").touch()
    (TMP / "ios-poll").write_text("0")       # the next poll is an odd one
    (TMP / "arp-log").write_text("")
    ios._arp_due = 0
    now = await ios.stats()
    assert now["ip"] == "10.9.9.9", now
    # Nothing in the log: the row has a real address, so there is nothing to
    # explain — the line is for a row that ends up with nothing at all.
    assert "no address" not in log_text(ios), log_text(ios)
    # Six more polls, with the phone's stderr landing in a different section
    # every other one — ssh folds it in wherever it arrives. The row has to
    # hold still: reading each poll on its own flickered it between the address
    # and usb. And the arp table is asked once every BATTERY_TICKS polls, not
    # every three seconds.
    for _ in range(6):
        assert (await ios.stats())["ip"] == "10.9.9.9", "the row flickered"
    assert (TMP / "arp-log").read_text().count("neigh") == 1, (TMP / "arp-log").read_text()

    # And when the arp table has nothing either: usb, and nothing said. Which
    # of the four commands this jailbreak left out is not something anybody can
    # act on, and the row already says what there is — the cable.
    (TMP / "no-arp").touch()
    ios._arp, ios._arp_due = "", 0
    ios.query_one(f"#log-{ios.uid}", RichLog).clear()
    now = await ios.stats()
    assert now["ip"] == "usb", now
    assert "not found" not in log_text(ios), log_text(ios)
    assert "no address" not in log_text(ios), log_text(ios)
    (TMP / "ssh-log").write_text("")
    for _ in range(6):
        assert (await ios.stats())["ip"] == "usb", "the row flickered"
    assert log_text(ios) == "", log_text(ios)
    # And it stops asking: four commands the phone does not have are four
    # failed execs on it every three seconds. The marker stays, because its
    # absence is how address() tells "no address" from "never asked".
    ssh_log = (TMP / "ssh-log").read_text()
    assert "ipconfig getifaddr" not in ssh_log, ssh_log[:300]
    assert "echo @ip;" in ssh_log, ssh_log[:300]

    # A phone reached over the network instead of the tunnel needs no command
    # on it at all: that host is the address.
    was = ios.ssh_host
    ios.ssh_host = "192.168.1.9"
    now = await ios.stats()
    assert now["ip"] == "192.168.1.9", now
    # But not when the batch never ran: one row claiming to know something
    # while the rest say ? is worse than the ?.
    assert await ios.address({}) == "?", await ios.address({})
    ios.ssh_host = was
    (TMP / "no-arp").unlink()
    (TMP / "ios-noipcmd").unlink()
    # And having stopped asking, it stays stopped: the panel is not sending the
    # four any more, so a phone that grows one of them back is not noticed for
    # as long as this panel is open. That is the trade the row is here for —
    # four failed execs every three seconds against a reading that does not
    # change on a phone — and closing the panel is what starts it over.
    now = await ios.stats()
    assert now["ip"] == "usb", now
    ios._no_ip_tool = False                  # what reopening the panel does
    now = await ios.stats()
    assert now["ip"] == "192.168.1.77", now
    print("PASS four tries, then arp, then usb — and the reason said once")

    # The battery is the one reading that does not come down the ssh
    # connection: it is a fresh usbmux round trip for a number that does not
    # move in three seconds, so it is read once every BATTERY_TICKS polls and
    # kept in between.
    (TMP / "battery-log").write_text("")
    ios._batt_due = 0
    for _ in range(3):
        await ios.stats()
    assert (TMP / "battery-log").read_text().count("batt") == 1, \
        (TMP / "battery-log").read_text()
    print("PASS the ios stats line is one usbmux call and one ssh round trip")

    # All applications listed (--all / list_all) so that TrollStore apps
    # (registered as system apps) appear, with com.apple.* filtered out.
    assert await settle(pilot, lambda: ios.packages == ["com.target.ios"]), ios.packages
    installer = (TMP / "installer-log").read_text()
    assert "--all" in installer or "list_all" in installer, installer
    assert "CFBundleExecutable" in installer, installer
    # And the command line before `list` existed: -l -o list_all, three fixed columns.
    with patch.dict(moabile._HELP, {("ideviceinstaller", "--install"): True}):
        (TMP / "installer-log").write_text("")
        await ios.load_packages()
        assert "list_all" in (TMP / "installer-log").read_text(), \
            (TMP / "installer-log").read_text()
        assert ios.packages == ["com.target.ios"], ios.packages
        assert not ios.executables and not ios.bundles, (ios.executables, ios.bundles)
    await ios.load_packages()                    # back to the current shape
    assert ios.executables["com.target.ios"] == "Target", ios.executables

    # TrollStore app test: non-Apple system app is preserved, while Apple apps are dropped
    (TMP / "ios-trollstore").touch()
    await ios.load_packages()
    assert "com.opa334.TrollStore" in ios.packages, ios.packages
    assert "com.apple.mobilesafari" not in ios.packages, ios.packages
    (TMP / "ios-trollstore").unlink()
    await ios.load_packages()
    # And the line when nothing comes back at all, which is the same answer the
    # android side gives when pm lists nothing: check that the tool reaches it.
    (TMP / "ios-noapps").touch()
    await ios.load_packages()
    assert ios.packages == [], ios.packages
    assert "no apps listed" in log_text(ios), log_text(ios)
    (TMP / "ios-noapps").unlink()
    await ios.load_packages()
    assert ios.packages == ["com.target.ios"], ios.packages
    ios.package = "com.target.ios"
    # Picking an app looks its bundle up once: iOS runs it as the executable
    # inside the bundle, which is both the syslog filter and the pid.
    await ios.package_chosen()
    assert ios.proc_name == "Target", ios.proc_name
    (TMP / "ios-running").touch()
    now = await ios.stats()
    assert now["pid"] == "4321", now          # off the process table, by path
    (TMP / "ios-running").unlink()
    now = await ios.stats()
    assert now["pid"] == "-", now
    print("PASS the ios stats line has the app's pid, by the executable it runs as")

    ios.focus()
    await pilot.pause()

    # And the server in that package is inert without the agent: one on the
    # phone without the other is not something to offer to start, because it
    # comes up, holds the port and cannot inject, with nothing saying why.
    (TMP / "ios-server-there").touch()
    assert (await ios.server_bytes()) is None, "a server with no agent was offered"
    (TMP / "ios-agent-there").touch()
    assert (await ios.server_bytes()) == 20971520, await ios.server_bytes()
    (TMP / "ios-server-there").unlink()
    (TMP / "ios-agent-there").unlink()
    print("PASS a frida-server with no agent beside it is not offered to start")

    # frida has published no bare ios binary for some time: it is a .deb, and
    # the server in it is inert without the agent that ships beside it.
    unpacked = moabile.CACHE / "frida-16.5.9-iphoneos-arm64"
    shutil.rmtree(unpacked, ignore_errors=True)
    (TMP / "scp-log").write_text("")
    await pilot.press("f")
    await confirm(pilot, app, "y")
    assert await settle(pilot, lambda: "is up, pid 9101" in log_text(ios), tries=300), log_text(ios)
    install = log_text(ios)
    # arm64e is an arm64 build: frida publishes no arm64e package.
    # And the build is named the way frida's own releases name it, which is
    # what the .deb fetched below is called.
    assert "iphoneos-arm64" in install and "arm64e" in install, install
    assert "iphoneos-arm64.deb" in (TMP / "curl-log").read_text(), (TMP / "curl-log").read_text()
    assert "unpack  2 files" in install, install
    pushed = (TMP / "scp-log").read_text()
    assert "/usr/sbin/frida-server" in pushed, pushed
    assert "/usr/lib/frida/frida-agent.dylib" in pushed, pushed
    assert (unpacked / "var/jb/usr/sbin/frida-server").is_file(), list(unpacked.rglob("*"))
    await ios.refresh_stats()
    assert "frida ● 9101" in _stats(ios), _stats(ios)
    # And the list is the same with a server up as without one: it comes off
    # the installer, and frida-ps is not asked at all.
    await ios.load_packages()
    assert ios.packages == ["com.target.ios"], ios.packages
    assert not (TMP / "frida-ps-log").exists(), (TMP / "frida-ps-log").read_text()
    print("PASS frida-server is pushed over scp and started over ssh")

    # A rootless jailbreak keeps its own userland under /var/jb, which is where
    # frida-server and its agent have to go — and what p has to take away
    # again. A rootful one has the same paths at the root.
    (TMP / "rootless").touch()
    await ios.describe()
    assert ios.jb == "/var/jb", ios.jb
    assert "rootless jailbreak" in log_text(ios), log_text(ios)
    paths = await ios.server_files("16.5.9", "arm64")
    assert paths is not None and [remote for _local, remote in paths] == [
        "/var/jb/usr/sbin/frida-server",
        "/var/jb/usr/lib/frida/frida-agent.dylib"], paths
    assert ios.server_junk == "/var/jb/usr/lib/frida", ios.server_junk
    (TMP / "rootless").unlink()
    await ios.describe()
    assert ios.jb == "", ios.jb
    paths = await ios.server_files("16.5.9", "arm64")
    assert paths is not None and [remote for _local, remote in paths] == [
        "/usr/sbin/frida-server", "/usr/lib/frida/frida-agent.dylib"], paths
    print("PASS a rootless jailbreak puts frida under /var/jb, a rootful one at the root")

    await pilot.press("t")
    assert await settle(pilot, lambda: ios.term.argv[:1] == ["ssh"], tries=200), ios.term.argv
    assert "mobile@127.0.0.1" in ios.term.argv, ios.term.argv
    assert "BatchMode=yes" not in ios.term.argv, "an interactive shell cannot refuse a password"
    ios.term.stop()
    await pilot.pause(0.2)
    print("PASS t opens an ssh session down the tunnel, password prompt allowed")

    (TMP / "ios-running").touch()                # so there is a pid to pin to
    (TMP / "syslog-log").write_text("")
    await pilot.press("l")
    await confirm(pilot, app)                    # only the selected app
    assert await settle(pilot, lambda: "syslog" in ios.streams, tries=200), ios.streams
    # The pid, and the tool asked for no filter at all: -p is idevicesyslog's
    # only one and it matches names, so passing one takes the stream away
    # before this side sees a line of it — and a name is the thing that
    # matches a process merely called something similar.
    assert ios.log_keep == "[4321]", ios.log_keep
    assert await settle(pilot, lambda: "running" in stream_text(ios, "syslog"), tries=200), \
        stream_text(ios, "syslog")
    assert "-p" not in (TMP / "syslog-log").read_text(), (TMP / "syslog-log").read_text()
    # What another process said never reaches the panel.
    assert "not the app" not in stream_text(ios, "syslog"), stream_text(ios, "syslog")
    assert "filtering on pid 4321" in log_text(ios), log_text(ios)
    await ios.refresh_stats()
    assert "syslog ●" in _stats(ios), _stats(ios)
    await pilot.press("l")
    assert await settle(pilot, lambda: "syslog" not in ios.streams), ios.streams

    # A filter that keeps nothing looks exactly like a device with nothing to
    # say, and on this relay it is usually neither: most of what an app logs
    # never arrives here at all. Said once, after enough has gone by to mean it.
    (TMP / "ios-syslog-noise").touch()
    await pilot.press("l")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "none from [4321]" in log_text(ios), tries=400), \
        log_text(ios)
    assert "noise 1" not in stream_text(ios, "syslog"), stream_text(ios, "syslog")
    await pilot.press("l")
    assert await settle(pilot, lambda: "syslog" not in ios.streams), ios.streams
    (TMP / "ios-syslog-noise").unlink()

    # Whole device: nothing is dropped, the other process included.
    await pilot.press("l")
    await confirm(pilot, app, "n")
    assert await settle(pilot, lambda: "not the app" in stream_text(ios, "syslog"), tries=200), \
        stream_text(ios, "syslog")
    assert ios.log_keep == "", ios.log_keep
    await pilot.press("l")
    assert await settle(pilot, lambda: "syslog" not in ios.streams), ios.streams

    # With the app stopped there is no pid, and the same answer as the android
    # side gives: no question, the whole device, one line saying why. The
    # tool's own -p is never used — it matches process *names*, so a second
    # process called something similar comes with it, and it takes the stream
    # away before this side sees a line of it.
    (TMP / "ios-running").unlink()
    (TMP / "syslog-log").write_text("")
    await pilot.press("l")
    assert await settle(pilot, lambda: "syslog" in ios.streams, tries=200), ios.streams
    assert not isinstance(app.screen, moabile.ConfirmScreen), "asked with no pid to answer"
    assert ios.log_keep == "", ios.log_keep
    assert "-p" not in (TMP / "syslog-log").read_text(), (TMP / "syslog-log").read_text()
    assert "no pid for com.target.ios" in log_text(ios), log_text(ios)
    await pilot.press("l")
    assert await settle(pilot, lambda: "syslog" not in ios.streams), ios.streams
    print("PASS the ios syslog is pinned to a pid here, and to nothing at the tool")

    iosfiles = TMP / "iosfiles"
    iosfiles.mkdir(exist_ok=True)
    ios.local_dir = str(iosfiles)
    await pilot.press("d")
    assert await on_screen(pilot, app, moabile.FilesScreen), app.screen
    files = app.screen
    entries = files.device.query_one(ListView)
    assert await settle(pilot, lambda: [n.value for n in entries._nodes]
                        == ["Library/", "Media/", "note-ios.txt"]), \
        [n.value for n in entries._nodes]
    entries.focus()
    select(entries, "note-ios.txt")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: (iosfiles / "note-ios.txt").exists(), tries=300), \
        log_text(ios)
    assert "pulled-from-/var/mobile/note-ios.txt" in (iosfiles / "note-ios.txt").read_text()
    # One tar stream, not scp: a bundle is hundreds of files with symlinks in
    # it, and scp on top of sftp resolves those instead of copying them.
    # MASTG-TECH-0053 stages the archive in /tmp on the phone; this pipes it,
    # so the device is left exactly as it was found.
    ssh_log = (TMP / "ssh-log").read_text()
    assert "tar cf - -C /var/mobile note-ios.txt" in ssh_log, ssh_log[-400:]
    assert ":/var/mobile/note-ios.txt" not in (TMP / "scp-log").read_text(), \
        "a pull still went through scp"
    # The same two keys go out as ssh commands rather than adb ones. The
    # index, not select(): activating the row would send the file again.
    entries.focus()
    entries.index = [n.value for n in entries._nodes].index("note-ios.txt")
    (TMP / "ios-edits").write_text("")           # so the wait below can read it
    await pilot.press("d")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "rm -f /var/mobile/note-ios.txt"
                        in (TMP / "ios-edits").read_text(), tries=300), \
        (TMP / "ios-edits").read_text()
    # MASTG-TECH-0059: the Data container, whose uuid is not the bundle's and
    # which nothing on the phone names after the app.
    await pilot.press("a")
    assert await settle(pilot, lambda: files.device.path
                        == "/var/mobile/Containers/Data/Application/CC-DD", tries=300), \
        files.device.path
    assert "metadata.plist" in (TMP / "ssh-log").read_text(), "the container was not looked up"
    print("PASS a finds the ios data container, which is not the bundle")

    await pilot.press("escape")
    assert await settle(pilot, lambda: not isinstance(app.screen, moabile.FilesScreen))
    print("PASS the file browser reaches the phone over ssh, both directions")

    await pilot.press("i")
    assert await settle(pilot, lambda: "jailbreak" in log_text(ios), tries=200), log_text(ios)
    info = log_text(ios)
    assert "Darwin iPhone" in info and "iPhone14,2" in info and "Sileo" in info, info
    # The frida row is a pid, not the process table it was read out of: the
    # table is how the phone answers without grep, and it is three hundred
    # lines long on a real one.
    assert re.search(r"frida\s+(pid \d+|not running)", info), info
    assert "backboardd" not in info, "the whole process table landed in the log"
    # The net row the android dump has had all along: one summary read one way
    # on both families. A phone without ipconfig gets the `-` every other row
    # here gets for a command the device has not got, not a forty-line dump.
    assert re.search(r"net\s+192\.168\.1\.77", info), info
    (TMP / "ios-noipcmd").touch()
    ios.query_one(f"#log-{ios.uid}", RichLog).clear()
    await ios.system_info()
    assert re.search(r"net\s+-", log_text(ios)), log_text(ios)
    (TMP / "ios-noipcmd").unlink()
    print("PASS i dumps what the phone is, over usbmux and ssh together")

    ipas = TMP / "ipas"
    ipas.mkdir(exist_ok=True)
    (ipas / "target.ipa").write_text("PK")
    (ipas / "notes.txt").write_text("not an ipa")
    ios.local_dir = str(ipas)
    # ideviceinstaller reports a refusal with an exit status of 0.
    (TMP / "badipa").touch()
    app.action_install()
    assert await on_screen(pilot, app, moabile.ScriptScreen), app.screen
    picked = app.screen.side.query_one(ListView)
    assert await settle(pilot, lambda: [n.value for n in picked._nodes] == ["target.ipa"]), \
        [n.value for n in picked._nodes]
    select(picked, "target.ipa")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "APIInternalError" in log_text(ios),
                        tries=300), log_text(ios)
    (TMP / "badipa").unlink()
    app.action_install()
    assert await on_screen(pilot, app, moabile.ScriptScreen), app.screen
    select(app.screen.side.query_one(ListView), "target.ipa")
    await confirm(pilot, app)
    assert await settle(pilot, lambda: "Install: Complete" in log_text(ios),
                        tries=300), log_text(ios)
    assert f"install {ipas}/target.ipa" in (TMP / "installer-log").read_text()
    # The refusal every unsigned ipa gets, including one repacked off a phone
    # by this very tool: nothing here can sign an app, so the message points at
    # the one thing on the device that makes it installable anyway.
    (TMP / "unsigned").touch()
    rc, out = await ios.install(f"{ipas}/target.ipa")
    assert rc != 0, out
    assert "AppSync Unified" in out, out
    (TMP / "unsigned").unlink()
    print("PASS an unsigned ipa is refused with the reason, not just a code")

    app.action_save_app()
    assert await on_screen(pilot, app, moabile.ScriptScreen), app.screen
    assert app.screen.pick_dir
    await pilot.press("s")
    ipa = ipas / "com.target.ios.ipa"
    assert await settle(pilot, lambda: ipa.exists(), tries=400), log_text(ios)
    with zipfile.ZipFile(ipa) as archive:
        names = archive.namelist()
    # An ipa is the bundle under Payload/, zipped on the host: nothing was
    # asked of the phone but a copy.
    assert "Payload/Target.app/Target" in names, names
    assert "Payload/Target.app/Info.plist" in names, names
    assert "tar cf - -C /var/containers/Bundle/Application/AA-BB Target.app" \
        in (TMP / "ssh-log").read_text(), "the bundle was not streamed out as one archive"
    assert "encrypted" in log_text(ios), log_text(ios)

    # Overwrite confirmation test for iOS
    app.action_save_app()
    assert await on_screen(pilot, app, moabile.ScriptScreen)
    await pilot.press("s")
    assert await on_screen(pilot, app, moabile.ConfirmScreen)
    await pilot.press("n")
    assert await settle(pilot, lambda: "export cancelled" in log_text(ios)), log_text(ios)
    print("PASS the installed bundle comes back as an ipa, repacked on the host")

    # And one that is not on the phone: the search over the Info.plists finds
    # nothing, and e says which two places it looked rather than failing bare.
    (TMP / "ios-nobundle").touch()
    kept_bundles, ios.bundles = ios.bundles, {}
    await ios.save_app(str(ipas))
    assert "no bundle on this phone" in log_text(ios), log_text(ios)
    ios.bundles = kept_bundles
    (TMP / "ios-nobundle").unlink()
    print("PASS an app that is not installed is said to be missing, not repacked")

    # And nowhere to stage the bundle: the same rule as the cache above, on the
    # other end of e. A full or read-only temporary directory is a line in the
    # panel, not an exception out of a worker.
    kept_mkdtemp = moabile.tempfile.mkdtemp

    def no_room(**_kw: object) -> str:
        raise OSError(28, "No space left on device")

    moabile.tempfile.mkdtemp = no_room  # type: ignore[assignment]
    try:
        await ios.save_app(str(ipas))
    finally:
        moabile.tempfile.mkdtemp = kept_mkdtemp
    assert "nowhere to stage" in log_text(ios), log_text(ios)
    print("PASS a temporary directory that cannot be made is not a crash either")

    # A phone with no grep on it looks exactly like one where the app is not
    # installed — and says nothing at all, because the 2>/dev/null that keeps
    # the unmatched globs quiet swallows the shell's "not found" too. The 127
    # is what tells the two apart, and the panel has to name the phone's
    # missing tool rather than blame the app.
    (TMP / "ios-nogrep").touch()
    ios.said_ok("grep")
    kept_bundles, ios.bundles = ios.bundles, {}
    assert await ios.bundle_dir() == "", log_text(ios)
    assert "no grep on the phone" in log_text(ios), log_text(ios)
    ios.bundles = kept_bundles
    (TMP / "ios-nogrep").unlink()
    print("PASS a phone with no grep says so, rather than reading as an app that is gone")

    (TMP / "ios-no-ioscpy").touch()
    app.action_mirror()
    assert await settle(pilot, lambda: "server tweak not found" in log_text(ios)), log_text(ios)
    assert "https://lautarovculic.github.io/ioscpy-repo/" in log_text(ios), log_text(ios)
    assert ios.mirror is None
    (TMP / "ios-no-ioscpy").unlink()
    print("PASS w warns and guides when ioscpy server tweak is not installed on the phone")

    app.action_mirror()
    assert await settle(pilot, lambda: ios.mirror is not None), log_text(ios)
    window = ios.mirror
    assert "ioscpy" in log_text(ios), log_text(ios)
    assert "tap the iPhone screen once" in log_text(ios), log_text(ios)
    app.action_mirror()
    assert await settle(pilot, lambda: ios.mirror is None), log_text(ios)
    assert window is not None and window.returncode is not None, "the ioscpy window was left unreaped"
    print("PASS w mirrors the phone with ioscpy and closes it again")

    # objection needs the app running, and nothing on the phone maps a bundle
    # id to a pid: the launch goes through open(1) and the check through the
    # process table, by the executable inside the bundle.
    (TMP / "ios-running").unlink(missing_ok=True)
    assert (await ios.app_pid()) is None, "a stopped app reported a pid"
    assert await ios.launch_app(), "a launch that worked was reported as a failure"
    assert "open com.target.ios" in (TMP / "ios-open").read_text()
    assert (await ios.app_pid()) == "4321", await ios.app_pid()

    # A phone without uikittools has no open at all. That is not a failure of
    # the app and not anything to fix from here, so nothing goes on screen:
    # the answer is "this phone cannot", and the caller is the one that says
    # what to do instead. No second go through sudo either — a command that is
    # not there is not there for root.
    (TMP / "ios-running").unlink(missing_ok=True)
    (TMP / "ios-noopen").touch()
    (TMP / "ssh-log").write_text("")
    ios.query_one(f"#log-{ios.uid}", RichLog).clear()
    assert not await ios.launch_app(), "a phone with no open reported a launch"
    assert log_text(ios) == "", log_text(ios)
    open_asked = [ln for ln in (TMP / "ssh-log").read_text().splitlines() if "open com.target" in ln]
    assert len(open_asked) == 1 and "sudo" not in open_asked[0], open_asked
    (TMP / "ios-noopen").unlink()
    # The same phone, saying nothing about it: a shell that puts its "not
    # found" where this end cannot read it still exits 127, and 127 is a
    # command that could not be run — not a refusal worth two lines of screen.
    (TMP / "ios-open-gone").touch()
    ios.query_one(f"#log-{ios.uid}", RichLog).clear()
    assert not await ios.launch_app(), "a phone with no open reported a launch"
    assert log_text(ios) == "", log_text(ios)
    (TMP / "ios-open-gone").unlink()
    # A refusal with nothing to say is still a refusal: reported for what it
    # was, rather than swallowed for having printed no reason.
    (TMP / "ios-open-mute").touch()
    assert not await ios.launch_app(), "a refused open was reported as a launch"
    open_said = log_text(ios)
    assert "open com.target.ios: exited 3" in open_said, open_said[-200:]
    assert "sudo open: exited 3" in open_said, open_said[-200:]
    assert (await ios.app_pid()) is None, "the app came up on a refused open"
    (TMP / "ios-open-mute").unlink()
    # And a phone that keeps open out of mobile's reach: refused first, then
    # started — and both halves said, rather than five seconds of nothing.
    # Launching an app is SpringBoard's job and SpringBoard is mobile's, so
    # open(1) is asked as the login user and only then through sudo — asked as
    # root first, it came back a success that launched nothing, and objection
    # had no process to attach to unless frida had spawned the app already.
    (TMP / "ios-open-needs-root").touch()
    (TMP / "ssh-log").write_text("")
    assert await ios.launch_app(), "the sudo launch was reported as a failure"
    assert "Operation not permitted" in log_text(ios), log_text(ios)
    open_asked = [ln for ln in (TMP / "ssh-log").read_text().splitlines() if "open com.target" in ln]
    assert len(open_asked) == 2, open_asked
    assert "sudo" not in open_asked[0] and "sudo" in open_asked[1], open_asked
    assert (await ios.app_pid()) == "4321", await ios.app_pid()
    (TMP / "ios-open-needs-root").unlink()
    print("PASS the app is launched as the login user, and through sudo only if refused")
    # And it resolves the executable again when what it has is for another
    # app. Off the app list, so it costs nothing on the phone.
    ios._proc_for, ios.proc_name = None, ""
    (TMP / "ssh-log").write_text("")
    assert (await ios.app_pid()) == "4321", await ios.app_pid()
    assert ios.proc_name == "Target", ios.proc_name
    assert "grep -als" not in (TMP / "ssh-log").read_text(), "the phone was searched anyway"
    # The search is the fallback for an installer too old to be asked for the
    # attribute, and then it happens once per app picked, not once per call:
    # objection asks ten times while it waits for the app to come up.
    kept, keptb = ios.executables, ios.bundles
    ios.executables, ios.bundles = {}, {}
    ios._proc_for, ios.proc_name = None, ""
    (TMP / "ssh-log").write_text("")
    assert (await ios.app_pid()) == "4321", await ios.app_pid()
    assert ios.proc_name == "Target", ios.proc_name
    assert (TMP / "ssh-log").read_text().count("grep -als") == 1, (TMP / "ssh-log").read_text()
    await ios.app_pid()
    assert (TMP / "ssh-log").read_text().count("grep -als") == 1, "the bundle was looked up twice"
    ios.executables, ios.bundles = kept, keptb
    print("PASS a stopped app is started with open(1) and found in the process table")

    # And that pid is what objection is given. The bundle id sends it through
    # frida's application list, which carries a pid only for an app frida is
    # already holding — on a phone that meant objection worked only after the
    # frida client had spawned the app once, and exited 1 every other time.
    (TMP / "ios-open").write_text("")
    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    await pilot.press("enter")
    assert await settle(pilot, lambda: ios.term.argv[:1] == ["objection"], tries=300), ios.term.argv
    assert ios.term.argv == ["objection", "-S", IOS_UDID, "-n", "4321", "start"], ios.term.argv
    assert "com.target.ios" in ios.term.label, ios.term.label
    # A pid is not enough on this family: iOS suspends an app that is off
    # screen, and attaching to a suspended process is a prompt that never
    # arrives. So it is brought to the front first — and nothing is said about
    # it, because there is nothing for anybody to do once it is on screen.
    assert "open com.target.ios" in (TMP / "ios-open").read_text(), \
        "the app was never brought to the front"
    assert "on the phone" not in log_text(ios), log_text(ios)

    # And on a phone with no open, the one thing worth interrupting for: only
    # the person holding it can put the app back on screen. Said in our own
    # words — what the shell called the missing command helps nobody.
    (TMP / "ios-noopen").touch()
    ios.query_one(f"#log-{ios.uid}", RichLog).clear()
    await ios.wake_app()
    assert "open com.target.ios on the phone" in log_text(ios), log_text(ios)
    assert "not found" not in log_text(ios), log_text(ios)

    # Same phone, app not running: o has no way to start it and nothing to
    # wait for, so it says which of the two the person at the keyboard has to
    # do. Ten seconds of polling a process table would have been the old
    # answer, and "would not start" the wrong reason for it.
    (TMP / "ios-running").unlink(missing_ok=True)
    began = time.monotonic()
    app.action_objection()
    assert await on_screen(pilot, app, moabile.ObjectionArgsScreen)
    await pilot.press("enter")
    assert await settle(pilot, lambda: "cannot be started from here" in log_text(ios),
                        tries=200), log_text(ios)
    assert time.monotonic() - began < 5, "waited for a launch that was never asked for"
    assert "not found" not in log_text(ios), log_text(ios)
    (TMP / "ios-noopen").unlink()
    (TMP / "ios-running").touch()
    ios.term.stop()
    await pilot.pause()
    print("PASS objection on the phone attaches to a pid, not to a bundle id")

    await pilot.press("f")                       # frida-server off again
    assert await settle(pilot, lambda: "frida-server stopped" in log_text(ios), tries=300), \
        log_text(ios)
    assert not (TMP / "ios-frida").exists(), "kill -9 never reached the server"

    # A tunnel that will not come up is asked for again by every status poll.
    # Saying so each time buried the panel under an error toast every three
    # seconds, so it is reported once and retried quietly.
    (TMP / "iproxy-dies").touch()
    ios.said_ok("tunnel-down")
    assert ios.tunnel is not None, "the panel never opened a tunnel"
    ios.tunnel.terminate()
    ios.tunnel.wait()
    for _ in range(3):
        assert not await ios.tunnel_up(), "a dead iproxy still reported a tunnel"
    assert log_text(ios).count("iproxy exited at once") == 1, log_text(ios)
    (TMP / "iproxy-dies").unlink()
    assert await ios.tunnel_up(), log_text(ios)
    # And one that comes up and then dies is restarted by the next poll, which
    # used to log its command line each time. The command line once per port,
    # the flapping once, and nothing after that.
    was_count = log_text(ios).count("$ iproxy")
    for _ in range(4):
        ios.tunnel.terminate()
        ios.tunnel.wait()
        assert await ios.tunnel_up(), log_text(ios)
    assert log_text(ios).count("$ iproxy") == was_count, log_text(ios)
    assert log_text(ios).count("keeps dropping") == 1, log_text(ios)
    print("PASS a tunnel that will not come up is reported once, not every poll")
    print("PASS a tunnel that flaps is restarted quietly, and said once")

    # Everything below drives the ssh login by hand, so the status poll is
    # held off: two callers asking for one connection at the same moment is a
    # race the app serialises but a test cannot observe.
    app._ticking = True
    # A tunnel some earlier run left behind holds the port, and the port is
    # remembered per device: retrying it every poll is how "iproxy exited at
    # once" turned into a phone that never came back.
    # An ephemeral port the kernel picks, so two of these suites running at
    # once do not fight over one number: what is under test is that a port
    # already held gets stepped over, not which port that is.
    blocker = socket.socket()
    blocker.bind(("127.0.0.1", 0))
    blocker.listen(1)
    taken = blocker.getsockname()[1]
    try:
        await ios.drop_tunnel()
        ios.ssh_port = taken                     # as if this were what was remembered
        assert await ios.tunnel_up(), log_text(ios)
        assert ios.ssh_port != taken, f"the taken port {taken} was used anyway"
    finally:
        blocker.close()
    print("PASS a local port already taken is stepped over, not retried forever")

    # Two questions about a port, and only one of them may be asked while
    # iproxy is binding it: a probe that binds, even for the instant it takes
    # to fail, takes the port away from iproxy — which came back as "iproxy
    # exited at once", telling whoever was there to go and unlock a phone that
    # had nothing to do with it.
    spare_probe = socket.socket()
    spare_probe.bind(("127.0.0.1", 0))
    spare = spare_probe.getsockname()[1]
    spare_probe.close()
    assert moabile.port_free(spare) and not moabile.port_listening(spare), spare
    held = socket.socket()
    held.bind(("127.0.0.1", spare))
    held.listen(8)
    try:
        assert not moabile.port_free(spare), spare
        assert moabile.port_listening(spare), spare
    finally:
        held.close()
    assert moabile.port_free(spare), "asking left the port bound"
    # And the wait uses the one that connects. port_free is still what picks
    # the port, so a couple of calls are its own; thirty are the wait loop.
    bound: list[int] = []
    was_free = moabile.port_free

    def record_free(port: int) -> bool:
        bound.append(port)
        return was_free(port)

    moabile.port_free = record_free
    try:
        await ios.drop_tunnel()
        assert await ios.tunnel_up(), log_text(ios)
    finally:
        moabile.port_free = was_free
    assert len(bound) <= 2, \
        f"port_free asked {len(bound)} times: either the wait loop binds again," \
        " or the port this panel wanted was taken and it had to scan"
    print("PASS the wait for the tunnel does not take the port away from iproxy")

    # u, or a panel closing, takes the tunnel away while it is still coming up:
    # what waited on it must give up quietly rather than reach for a process
    # that is gone, or blame the phone for a terminate of ours.
    await ios.drop_tunnel()
    coming = asyncio.create_task(ios.tunnel_up())
    await asyncio.sleep(0.2)                 # inside its first wait
    await ios.drop_tunnel()
    assert await coming is False, "a tunnel taken away while opening was called up anyway"
    assert "tunnel-down" not in ios._said, \
        "our own drop_tunnel was reported as the phone's fault"
    print("PASS a tunnel taken away while it opens is given up on, not blamed on the phone")


async def phase_ios_login(app, pilot) -> None:
    """the ssh account: which one, what it can reach, and what sudo covers.

    Split from phase_ios, which had grown past six hundred lines: this half
    starts from the panel rather than from wherever the half above left the
    screen, and it is the only one that touches the login.
    """
    ios = app.panel(IOS_UDID)

    # Whatever the phases above left on screen, the login tests start from
    # the panel: a modal still up would eat every key they press.
    for _ in range(4):
        if app.screen is app.screen_stack[0]:
            break
        await pilot.press("escape")
        await pilot.pause(0.1)
    assert app.screen is app.screen_stack[0], app.screen

    ios.focus()
    await pilot.pause()

    async def login_as(user: str) -> None:
        """Drive u: which account, host and port this phone is reached with."""
        await pilot.press("u")
        assert await on_screen(pilot, app, moabile.AskScreen), app.screen
        app.screen.query_one("#answer", Input).value = f"{user}@127.0.0.1:{ios.ssh_port}"
        await pilot.press("enter")
        assert await settle(pilot, lambda: ios.ssh_user == user, tries=200), ios.ssh_user

    try:
        # Anything the poll has already said about the old login is not an
        # answer about the new one: u is the change made to fix it, and
        # whether it worked has to reach the screen rather than being held
        # back as something said once already.
        ios.say_once("stats", "stats unavailable: something about the old login")
        assert "stats" in ios._said, ios._said
        await login_as("root")                   # u really changes the account…
        assert ios.ssh_user == "root", ios.ssh_user
        assert "stats" not in ios._said, ios._said
        await login_as("mobile")                 # …and back, which is the default
        assert (ios.ssh_user, ios.ssh_host) == ("mobile", "127.0.0.1"), ios.ssh_user
        assert await settle(pilot, lambda: ios.packages and app.screen is app.screen_stack[0],
                            tries=400), (ios.packages, app.screen)
        # The default every jailbreak ships with is what it starts from, and it
        # never reaches a command line for ps to show or a file on disk.
        assert ios.password == "alpine", ios.password
        # Keys are never offered on the connection that authenticates: sshd
        # counts each one as a failed try and drops the connection before it
        # ever asks for a password.
        auth = ios.ssh_argv("-M", "-N", batch=False)
        assert "PubkeyAuthentication=no" in auth, auth
        # ControlPersist would fork the master into the background the instant it
        # authenticated, exiting the process open_master watches — which it could
        # only report as a refused password, once per panel opened.
        assert "ControlPersist=no" in auth and "ControlPersist=30" not in auth, auth
        # The prompt is not always the literal "password:": keyboard-interactive
        # puts the account in the middle of it.
        for shape in ("root@host's password: ",
                      "(mobile@localhost) Password for mobile@some-iPhone: ",
                      "Password:"):
            assert re.search(moabile.SSH_PROMPT, shape, re.IGNORECASE), shape
        assert not re.search(moabile.SSH_PROMPT,
                              "Permission denied (publickey,password).", re.IGNORECASE)
        assert "PreferredAuthentications=keyboard-interactive,password" in auth, auth
        assert "BatchMode=yes" not in auth, auth
        assert "BatchMode=yes" in ios.ssh_argv("id"), ios.ssh_argv("id")
        assert "alpine" not in (TMP / "ssh-log").read_text(), "the password reached a command line"
        # A non-interactive ssh has neither /usr/sbin nor anything a rootless
        # jailbreak keeps under /var/jb on its PATH, so every command carries
        # the export — and sudo replaces the PATH it is handed with its own
        # secure_path, so it is inside the quoting as well as outside it.
        (TMP / "ssh-log").write_text("")
        await ios.run("id", root=False)
        assert "export PATH=" in (TMP / "ssh-log").read_text(), (TMP / "ssh-log").read_text()
        (TMP / "ssh-log").write_text("")
        await ios.run("id")
        sudoed = next(ln for ln in (TMP / "ssh-log").read_text().splitlines() if ";id'" in ln)
        assert sudoed.count("export PATH=") == 2, sudoed
        print("PASS every command carries the PATH a rootless jailbreak needs")
        assert not list(Path(TMP).glob("*.json")), "a state file is back"
        # Nothing of ours goes onto the phone to make this work: no key, no agent.
        assert "ssh-copy-id" not in Path(moabile.__file__).read_text(), "a key is being installed"
        print("PASS the login is a password, never a key left on the phone")

        # Holding the lock is what the app does around opening a connection,
        # and what keeps a login still settling in the background from
        # opening one underneath these checks.
        async with ios.master_lock:
            # The connection that carries everything else: opened on a pty of its
            # own, and only adopted once it is really up. A refused ssh sits there
            # re-prompting, alive and carrying nothing.
            (TMP / "ios-pw-changed").touch()
            await ios.drop_master()
            (TMP / "ssh-master").unlink(missing_ok=True)
            assert await ios.open_master("alpine") != "", "a refused password reported a connection"
            assert ios.master is None, "a refused ssh was kept as the master"
            assert await ios.open_master("not-alpine") == "", log_text(ios)
            assert ios.master is not None and ios.master.poll() is None, ios.master
            print("PASS the master is opened with a password and adopted only once it is up")

            # ssh leaves its control socket behind when it is killed rather than
            # asked to close, and -M will not reuse one it finds — so a socket
            # an older run left there had every open asking for a password.
            await ios.drop_master()
            (TMP / "ssh-master").unlink(missing_ok=True)
            Path(ios.control_path()).write_text("a socket an earlier run left")
            assert await ios.open_master("not-alpine") == "", log_text(ios)
            assert ios.master is not None and ios.master.poll() is None, ios.master
            print("PASS a control socket left behind is cleared, not asked around")

            # The password is typed when ssh stops echoing, not when the question
            # appears: the terminal switch that comes with the question throws away
            # anything already typed, which is how a correct password went nowhere.
            # Where that switch cannot be read back, the prompt itself is the cue.
            (TMP / "ios-echo-on").touch()
            await ios.drop_master()
            (TMP / "ssh-master").unlink(missing_ok=True)
            assert await ios.open_master("not-alpine") == "", log_text(ios)
            (TMP / "ios-echo-on").unlink()
            print("PASS the prompt is answered on the echo going off, or a beat after it shows")

            # And on that path the terminal is still echoing, so the password
            # comes straight back down the pty as input — which is the one
            # thing in here that must not reach the panel log or an svg of the
            # screen. A refusal that says nothing after it used to leave the
            # password as the last line, which is exactly what gets reported.
            (TMP / "ios-echo-on").touch()
            (TMP / "ios-quiet-refusal").touch()
            await ios.drop_master()
            (TMP / "ssh-master").unlink(missing_ok=True)
            Path(ios.control_path()).unlink(missing_ok=True)
            # The wrong one, since this phone's is not-alpine by now: only a
            # refusal reports anything at all.
            refusal = await ios.open_master("alpine")
            assert refusal and "alpine" not in refusal, refusal
            assert "alpine" not in log_text(ios), log_text(ios)
            (TMP / "ios-quiet-refusal").unlink()
            (TMP / "ios-echo-on").unlink()
            print("PASS the password is never in what ssh is reported to have said")

        # Wrong default: asked once, masked, and kept in memory rather than saved.
        await ios.drop_master()
        ios.password, ios.master_said = "alpine", False
        await pilot.press("i")               # any device command wants the connection
        assert await on_screen(pilot, app, moabile.AskScreen, tries=400), \
            app.screen
        assert "password for" in app.screen.title_text, app.screen.title_text
        assert app.screen.query_one("#answer", Input).password is True, "the password was shown"
        app.screen.query_one("#answer", Input).value = "not-alpine"
        await pilot.press("enter")
        assert await settle(pilot, lambda: ios.password == "not-alpine", tries=400), ios.password
        assert await settle(pilot, lambda: ios.master is not None
                            and ios.master.poll() is None, tries=400), ios.master
        assert not list(Path(TMP).glob("*.json")), "a state file is back"
        print("PASS a password the default does not open is asked for, masked, and never stored")

        # Refused once is refused until something asks again: the connection is
        # wanted every three seconds, and a prompt that often is unusable.
        await ios.drop_master()
        ios.master_said = True
        rc, out = await ios.run("id")
        assert rc != 0 and "no ssh connection" in out, (rc, out)
        assert app.screen is app.screen_stack[0], "it asked again on the next command"
        ios.master_said = False
        assert await ios.open_master(ios.password) == "", log_text(ios)
        print("PASS a refused password is not asked for again on every command")
    finally:
        # Back to a phone with the default password, and a connection that will
        # open with it, for everything after this.
        (TMP / "ios-pw-changed").unlink(missing_ok=True)
        await ios.drop_master()
        ios.password, ios.master_said = "alpine", False

    # Root as mobile is sudo, the way root as shell on android is su.
    (TMP / "ssh-log").write_text("")
    await ios.describe()
    assert ios.root is True, log_text(ios)
    assert "sudo -S -p" in (TMP / "ssh-log").read_text(), (TMP / "ssh-log").read_text()
    (TMP / "ios-nosudo").touch()
    await ios.describe()
    assert ios.root is False, "a phone with no sudo reported root"
    (TMP / "ios-nosudo").unlink()
    print("PASS as a non-root login every command goes through sudo")

    await ios.describe()
    assert ios.root is True, log_text(ios)
    # scp runs as the login user, so it cannot write where frida-server goes:
    # the file lands where mobile can put it and sudo moves it into place.
    (TMP / "scp-staged").write_text("")
    (TMP / "ios-edits").write_text("")
    rc, out = await ios.push("/tmp/some-frida-server", ios.server_path)
    assert rc == 0, out
    staged_txt = (TMP / "scp-staged").read_text()
    assert "/var/mobile/.moabile-" in staged_txt and "some-frida-server" in staged_txt, staged_txt
    assert re.search(
        r"mv -- /var/mobile/\.moabile-\d+-[0-9a-f]{8} /usr/sbin/frida-server",
        (TMP / "ios-edits").read_text(),
    ), (TMP / "ios-edits").read_text()
    print("PASS a push scp cannot make as mobile is staged and moved as root")

    # The host is whatever was typed at u, and an IPv6 literal is written in
    # brackets — which the stats line, being markup, reads as a style it cannot
    # resolve. It is a row on the screen, so it has to arrive escaped.
    (TMP / "ios-noip").touch()
    was_host = ios.ssh_host
    for host in ("[fe80::1%en0]", "[/]"):
        ios.ssh_host = host
        await ios.refresh_stats()
        await pilot.pause()
        assert host in _stats(ios), (host, _stats(ios))
    ios.ssh_host = was_host
    (TMP / "ios-noip").unlink()
    print("PASS an address the panel was pointed at is a row, not markup")

    ios.ssh_user = moabile.IOS_DEFAULT_USER       # back to the rest of the suite

    await ios.drop_tunnel()
    app._ticking = False

    # Client and server have to be the same version, and the error frida
    # prints for a mismatch names neither number.
    (TMP / "ios-frida").touch()
    (TMP / "ios-frida-version").write_text("16.0.1")
    await ios.ensure_frida()
    assert await settle(pilot, lambda: "16.0.1 on the device" in log_text(ios)), log_text(ios)
    (TMP / "ios-frida-version").unlink()
    (TMP / "ios-frida").unlink(missing_ok=True)
    print("PASS a frida-server that does not match the client is called out")

    # p takes the agent with the server: frida-server loads it from beside
    # itself, so one without the other is dead weight on the phone.
    junk = ios.server_junk
    assert junk.endswith("/usr/lib/frida"), junk
    (TMP / "ios-edits").write_text("")
    await pilot.press("p")
    await confirm(pilot, app, "y")
    # On the edits file, not the log: "removed" is already in there from the
    # browser, and a wait that is satisfied before the work starts proves none.
    assert await settle(pilot, lambda: "rm -rf" in (TMP / "ios-edits").read_text(),
                        tries=300), (TMP / "ios-edits").read_text()
    edits = (TMP / "ios-edits").read_text()
    assert "/usr/sbin/frida-server" in edits and "/usr/lib/frida" in edits, edits
    print("PASS p takes the frida agent off the phone with the server")

    tunnel = ios.tunnel
    await app.toggle_panel(IOS_UDID)             # close the panel
    assert tunnel is not None and tunnel.returncode is not None, "the tunnel outlived its panel"
    (TMP / "ios").unlink()
    await app.refresh_devices()
    assert IOS_UDID not in app.serials, app.serials
    assert len(app.panels) == 2, app.panels
    print("PASS closing an ios panel takes its iproxy tunnel with it")


async def phase_teardown(app, pilot) -> None:
    """what happens when panels and devices go away."""

    # With no panel open every key used to do nothing at all, silently.
    notes: list[str] = []
    app.notify = lambda message, **_kw: notes.append(message)
    for serial in list(app.serials):
        if app.panel(serial):
            await app.toggle_panel(serial)
    assert not app.panels, app.panels
    assert app.query_one("#empty").display, "no hint where the panels used to be"
    assert app.sub_title == "no device", app.sub_title
    # Focus can still be sitting in the sidebar filter, which would eat every
    # letter before it ever reached a binding.
    app.set_focus(None)
    await pilot.pause(0.3)
    notes.clear()
    for key in ("f", "s", "o", "w", "t", "l", "d", "i", "k"):
        await pilot.press(key)
    await pilot.pause()
    # any, not all: work left over from the frida phase reports itself here too.
    assert any("no device panel" in note for note in notes), notes
    assert len([n for n in notes if "no device panel" in n]) == 9, notes
    print("PASS actions explain themselves when no panel is open")

    # And b with no panel to hand the keyboard to: the sidebar goes invisible,
    # so it must not keep it — enter and the arrows would be going to a list of
    # rows nobody can see. It only ever handed focus over where a panel existed.
    app.query_one("#devices", ListView).focus()
    await pilot.pause()
    await pilot.press("b")
    await pilot.pause()
    assert app.query_one("#side").display is False, "b did not hide the sidebar"
    assert app.focused is None, app.focused
    notes.clear()
    await pilot.press("i")                   # and the keys still reach the app
    await pilot.pause()
    assert any("no device panel" in note for note in notes), notes
    await pilot.press("b")                   # back again, for what comes after
    await pilot.pause()
    assert app.query_one("#side").display is True, "b did not bring the sidebar back"
    print("PASS b hiding the sidebar does not leave the keyboard inside it")

    # Unplugging has to take the panel and everything it started with it.
    await app.toggle_panel("emulator-5556")
    panel = app.panel("emulator-5556")
    panel.start_stream("logcat", "adb", "-s", "emulator-5556", "logcat")
    assert await settle(pilot, lambda: "logcat" in panel.streams), panel.streams
    (TMP / "unplugged").touch()
    await app.refresh_devices()
    assert await settle(pilot, lambda: app.panel("emulator-5556") is None), app.serials
    assert not panel.streams, "a stream outlived the device it was reading"
    assert app.serials == ["emulator-5554"], app.serials
    print("PASS unplugging a device closes its panel and its streams")

    # Nothing attached at all: the middle of the screen and the title bar have
    # to say so, rather than leaving an empty box and a bare name.
    (TMP / "gone").touch()
    await app.refresh_devices()
    assert await settle(pilot, lambda: app.serials == []), app.serials
    assert app.sub_title == "no device", app.sub_title
    assert "no device attached" in str(app.query_one("#empty").render()), \
        str(app.query_one("#empty").render())
    assert "no panel" in str(app.query_one("#pkghead").render()), \
        str(app.query_one("#pkghead").render())
    (TMP / "gone").unlink()
    print("PASS with no device attached the screen says so, not nothing")

    # Attached but not usable: adb calls it unauthorized, and dropping it
    # silently is how "nothing attached" ends up on screen with a cable in.
    (TMP / "locked").touch()
    await app.refresh_devices()
    assert await settle(pilot, lambda: app.waiting == [("emulator-5554", "unauthorized")]), \
        app.waiting
    assert app.serials == [], app.serials
    middle = str(app.query_one("#empty").render())
    assert "unauthorized" in middle and "prompt" in middle, middle
    rows = app.query_one("#devices", ListView)
    assert [str(node.query_one(Label).render()) for node in rows._nodes] == \
        ["✗ emulator-5554  unauthorized"], [str(n.query_one(Label).render()) for n in rows._nodes]
    notes.clear()
    await app.toggle_panel("emulator-5554")
    assert not app.panels, "a panel opened on an unauthorized device"
    assert notes and "unauthorized" in notes[-1], notes
    (TMP / "locked").unlink()
    await app.refresh_devices()
    assert await settle(pilot, lambda: app.serials == ["emulator-5554"]), app.serials
    # adb's own chatter is not a device. The fake prints the header twice, the
    # way a cold daemon does with its two startup lines, and those used to come
    # back as a device called "List" that was "of".
    assert app.waiting == [], app.waiting
    print("PASS an unauthorized device is listed and explained, not hidden")

    # A panel that goes away must not keep the keyboard: every key would go to
    # a widget that is no longer on screen, and the app would look dead.
    assert app.focused is None or app.focused in app.screen.query("*"), app.focused

    # q is next to every other key, and a panel can be holding a frida session:
    # it asks, and only the yes actually leaves.
    exited: list[object] = []
    app.exit = lambda *a, **kw: exited.append(a)
    await pilot.press("q")
    await confirm(pilot, app, "n")
    await pilot.pause(0.3)
    assert not exited, "no kept the app open, but it quit anyway"
    await pilot.press("q")
    assert await on_screen(pilot, app, moabile.ConfirmScreen), app.screen
    await pilot.press("escape")              # escape is the same as no
    await pilot.pause(0.3)
    assert not exited, "escape quit the app"
    await pilot.press("ctrl+q")              # Textual's own quit key, same path
    assert await on_screen(pilot, app, moabile.ConfirmScreen), app.screen
    await pilot.press("n")
    await pilot.pause(0.3)
    assert not exited, "ctrl+q skipped the question"
    await pilot.press("q")
    await confirm(pilot, app, "y")
    assert await settle(pilot, lambda: bool(exited)), "y did not quit"
    print("PASS quitting asks first, and only yes leaves")


async def phase_edge_cases(app, pilot) -> None:
    """Exercise remaining UI action branches and error notifications."""
    notes4: list[str] = []
    orig_notify4 = app.notify
    app.notify = lambda msg, **_kw: notes4.append(str(msg))  # type: ignore[assignment]
    try:
        panel = app.panels[0]
        panel.focus()
        await pilot.pause()
        fs = moabile.FilesScreen(panel)
        app.push_screen(fs)
        assert await on_screen(pilot, app, moabile.FilesScreen)
        fs.action_focus_host()
        await pilot.pause()
        assert fs.focused_side() is fs.host
        fs.action_focus_device()
        await pilot.pause()
        assert fs.focused_side() is fs.device
        old_remote_path = fs.device.path
        fs.action_up()
        assert fs.device.path != old_remote_path or old_remote_path == "/"
        old_pkg = panel.package
        panel.package = ""
        fs.action_app_dir()
        assert await settle(
            pilot, lambda: any(moabile.NO_APP in n for n in notes4),
        ), notes4
        panel.package = old_pkg
        fs.dismiss(None)
        await settle(pilot, lambda: type(app.screen) is not moabile.FilesScreen)

        old_tool = panel.mirror_tool
        panel.mirror_tool = "nonexistent_mirror_tool_xyz"
        app.action_mirror()
        assert await settle(
            pilot,
            lambda: "nonexistent_mirror_tool_xyz is not installed" in log_text(panel),
        ), log_text(panel)
        assert any("nonexistent_mirror_tool_xyz is not installed" in n for n in notes4), notes4
        panel.mirror_tool = old_tool
    finally:
        app.notify = orig_notify4  # type: ignore[method-assign]

    # CodeshareScreen fetch error paths
    cs_err = moabile.CodeshareScreen(needle="fail_query")
    cs_err_where = MagicMock()
    with patch.object(cs_err, "query_one", side_effect=lambda sel, *a: cs_err_where if "#where" in sel else MagicMock()), \
         patch("moabile.sh", return_value=(7, "connection failed")):
        assert await cs_err.fetch() is None

    cs_err_browse = moabile.CodeshareScreen()
    cs_err_browse.site_pages = 5
    with patch.object(cs_err_browse, "query_one", side_effect=lambda sel, *a: cs_err_where if "#where" in sel else MagicMock()), \
         patch("moabile.sh", return_value=(7, "connection failed")):
        assert await cs_err_browse.fetch() is None

    # stream tail exceeding MAX_LINE_BYTES without newline
    panel.start_stream(
        "test_cut", sys.executable, "-c",
        "import sys, time; sys.stdout.write('x' * 1000010); sys.stdout.flush(); time.sleep(0.3)",
    )
    assert await settle(
        pilot,
        lambda: "test_cut" in panel.stream_panes and bool(panel.stream_panes["test_cut"]._raw),
    )
    panel.stop_stream("test_cut")


async def main() -> None:
    # A helper named run() would shadow App.run() and the TUI would never start.
    assert moabile.MOABile.run is App.run, "MOABile.run shadows Textual's App.run"

    assert await moabile._nothing() == (0, "")
    assert moabile.ios_memory([]) == "?"
    assert moabile.ios_memory(["hw.memsize 8589934592", "page size of 16384",
                               "Pages free: 100000", "Pages inactive: 50000",
                               "Pages speculative: 50000"]) != "?"
    assert moabile.mac_key("0:a:b:c:d:e") == "00:0a:0b:0c:0d:0e"
    assert moabile.mac_key("00-0A-0B-0C-0D-0E") == "00:0a:0b:0c:0d:0e"
    assert moabile.pid_of([], "Target") is None
    assert moabile.pid_of([" 1234 /Applications/Target.app/Target"], "Target") == "1234"
    assert moabile.pid_of([" 1234 /Applications/TargetHelper.app/TargetHelper"], "Target") is None
    assert moabile.pid_of([" 1234 /Applications/Target.app/Target"], "") is None
    # Apps sharing the same executable name (e.g. AppStable, App-Beta, AppAlpha)
    ps_shared = [
        " 1001 /private/var/containers/Bundle/Application/UUID-STABLE/AppStable.app/AppExecutable",
        " 2002 /private/var/containers/Bundle/Application/UUID-BETA/App-Beta.app/AppExecutable",
        " 3003 /private/var/containers/Bundle/Application/UUID-ALPHA/AppAlpha.app/AppExecutable",
    ]
    b_stable = "/var/containers/Bundle/Application/UUID-STABLE/AppStable.app"
    b_beta = "/var/containers/Bundle/Application/UUID-BETA/App-Beta.app"
    b_alpha = "/var/containers/Bundle/Application/UUID-ALPHA/AppAlpha.app"
    assert moabile.pid_of(ps_shared, "AppExecutable", b_stable) == "1001"
    assert moabile.pid_of(ps_shared, "AppExecutable", b_beta) == "2002"
    assert moabile.pid_of(ps_shared, "AppExecutable", b_alpha) == "3003"
    assert moabile.pid_of([ps_shared[0], ps_shared[2]], "AppExecutable", b_beta) is None
    assert moabile.pid_of([ps_shared[1]], "AppExecutable", b_stable) is None
    assert moabile.last_line("") == ""
    assert moabile.last_line("  first\n  second  \n\n") == "second"
    assert moabile.not_there("sh: open: not found") is True
    assert moabile.not_there("No such file or directory") is True
    assert moabile.not_there("Success") is False
    assert moabile.first({"sec": ["foo 123 bar"]}, "sec", r"foo (\d+) bar") == "123"
    assert moabile.first({}, "sec") is None
    with patch.dict(moabile._HELP, {("ideviceinstaller", "--install"): True}):
        assert await moabile.installer_takes_commands() is False
        moabile._HELP[("ideviceinstaller", "--install")] = False
        assert await moabile.installer_takes_commands() is True

    parsed = moabile.sections("@batt\n  level: 87\n@load\n0.4 0.3\n@frida\n")
    assert parsed == {"batt": ["  level: 87"], "load": ["0.4 0.3"], "frida": []}, parsed
    assert moabile.sections("noise before any marker") == {}
    for text in ("", "@", "@@", "\r\n", "@" * 500, "@k\nv", "\x00@k\nv"):
        moabile.sections(text)
    for colour in ("", "default", "brown", "zzz", "ffffff", "GGGGGG", "[/]", "\x00"):
        moabile.pyte_color(colour)
    assert moabile.pyte_color("brown") == "yellow" and moabile.pyte_color("default") is None
    assert moabile.pyte_color("ff8800") == "#ff8800"
    # Real codeshare markup: slug out of the URL (not the display title),
    # likes out of the icon line, pager out of the ?page= links.
    real = article("Gand3lf", "xamarin-antiroot", "Xamarin AntiRoot", "11",
                   "Bypass antiroot detection for Xamarin apps! &quot;quoted&quot;")
    scripts, pages = moabile.parse_codeshare(real + f'<ul class="pagination">{PAGER}</ul>')
    assert pages == 4 and len(scripts) == 1, (pages, scripts)
    assert scripts[0].slug == "Gand3lf/xamarin-antiroot", scripts[0]
    assert scripts[0].title == "Xamarin AntiRoot" and scripts[0].likes == "11", scripts[0]
    assert scripts[0].about == 'Bypass antiroot detection for Xamarin apps! "quoted"', scripts[0]
    # A page of nothing, half an entry, or an owner page with no project must
    # come back empty rather than raise inside the worker.
    for junk in ("", "<article>", '<article><h2><a href="/@x/">t</a></h2>', "?page=x", "<p>x</p>"):
        assert moabile.parse_codeshare(junk) == ([], 1), junk
    # The same rule one step further in: what the device calls an app ends up
    # as a path on this machine, so an identifier that is a path is not one
    # this takes either. The dot is what the ios app list's header row fails.
    # One rule for shortening a serial, and the ends are what tell two udids
    # apart: a cut off the front drops the only characters that differ. An
    # android serial is short enough to come back whole.
    assert moabile.short_serial("emulator-5554") == "emulator-5554"
    short = moabile.short_serial(IOS_UDID)
    assert len(short) == 15 and short.startswith(IOS_UDID[:10]) \
        and short.endswith(IOS_UDID[-4:]), short
    for good in ("com.target.app", "com.example.app-1", "a.b"):
        assert moabile.is_package(good), good
    for bad in ("../../etc/passwd", "com.evil app", "CFBundleIdentifier", "",
                "com..evil", "/etc/passwd", "com.x/y", "com.x\ny"):
        assert not moabile.is_package(bad), bad
    # The slug ends up in frida's argument list, so a page that puts a space or
    # a flag in one is not a slug this takes: skipped, not passed on.
    hostile = '<article><h2><a href="/@evil/x -l /etc/shadow/">t</a></h2></article>'
    assert moabile.parse_codeshare(hostile) == ([], 1), moabile.parse_codeshare(hostile)
    # Nothing of the run is written anywhere but the frida-server cache, which
    # is a cache: regenerable, in the place caches go, and one version deep.
    assert not [p for p in Path(TMP).iterdir()
                if p.is_file() and p.suffix in (".json", ".conf", ".ini")], \
        list(Path(TMP).iterdir())
    # A binding naming an action that does not exist fails silently at runtime.
    for cls_screen in (moabile.MOABile, moabile.DepsScreen, moabile.ArgsScreen,
                       moabile.FridaArgsScreen, moabile.ObjectionArgsScreen,
                       moabile.PresetsScreen, moabile.ConfirmScreen,
                       moabile.FilesScreen, moabile.ScriptScreen, moabile.CodeshareScreen):
        for binding in cls_screen.BINDINGS:
            if isinstance(binding, moabile.Binding):
                assert hasattr(cls_screen, f"action_{binding.action}"), (cls_screen.__name__, binding.action)
    app_bindings = [b for b in moabile.MOABile.BINDINGS if isinstance(b, moabile.Binding)]
    assert {b.key for b in app_bindings} == {
        "r", "b", "f", "s", "o", "w", "t", "l", "slash", "f8", "d", "a", "e",
        "x", "i", "u", "p", "k", "v", "m", "h", "q",
    }
    # A key that stands for nothing in the word beside it has to be memorised
    # twice, so the bar is built the other way round: the label is chosen to
    # start with its key. Those that cannot: b for sidebar, slash for log filter,
    # f8 for leave terminal, d for files, x for wipe, k for clear, and v for svg.
    off = [(b.key, b.description) for b in app_bindings
           if not b.description.startswith(b.key)]
    assert off == [
        ("b", "sidebar"), ("slash", "log filter"),
        ("f8", "leave terminal"), ("d", "files"), ("x", "wipe"), ("k", "clear"), ("v", "svg"),
    ], off
    # The bar has room for a word each, so the whole sentence lives in the
    # tooltip — which is what hovering a key and the h panel show.
    assert all(b.tooltip for b in app_bindings), \
        [b.key for b in app_bindings if not b.tooltip]
    print("PASS every binding resolves to an action that exists")

    # The logo measures itself for viewport size checks.
    assert moabile.LOGO_ROWS == len(moabile.LOGO.splitlines()), moabile.LOGO_ROWS
    assert moabile.LOGO_COLS == max(len(ln) for ln in moabile.LOGO.splitlines())
    print("PASS the logo measures itself, and carries no markup that breaks it")

    # Every colour either theme writes with lands on one of three grounds, and
    # a status colour nobody can read is not a status. WCAG AA is 4.5:1, and a
    # hex nudged by hand is exactly how that gets lost.
    def channel(value: float) -> float:
        value /= 255
        return value / 12.92 if value <= 0.04045 else ((value + 0.055) / 1.055) ** 2.4

    def luminance(colour: str) -> float:
        r, g, b = (int(colour.lstrip("#")[i:i + 2], 16) for i in (0, 2, 4))
        return 0.2126 * channel(r) + 0.7152 * channel(g) + 0.0722 * channel(b)

    def contrast(one: str, two: str) -> float:
        top, bottom = sorted((luminance(one), luminance(two)), reverse=True)
        return (top + 0.05) / (bottom + 0.05)

    assert round(contrast("#ffffff", "#000000")) == 21, contrast("#ffffff", "#000000")
    for theme in (moabile.DARK, moabile.LIGHT):
        for role in ("foreground", "primary", "secondary", "accent",
                     "success", "warning", "error"):
            for ground in (theme.background, theme.surface, theme.panel):
                assert ground is not None
                ratio = contrast(getattr(theme, role), ground)
                assert ratio >= 4.5, (theme.name, role, ground, round(ratio, 2))
    print("PASS both themes clear 4.5:1 for every colour on every ground")

    # libusbmuxd 2.0 changed iproxy's argument order, so both shapes are
    # spelled out here: guessing wrong is a tunnel that never comes up.
    with patch.dict(moabile._HELP, {("iproxy", "--udid"): True}):
        assert await moabile.iproxy_argv(2222, "UDID") == ["iproxy", "2222:22", "-u", "UDID"]
        moabile._HELP[("iproxy", "--udid")] = False
        assert await moabile.iproxy_argv(2222, "UDID") == ["iproxy", "2222", "22", "UDID"]

    # A .deb is parsed here rather than shelled out to dpkg, so what is not one
    # has to come back as an error and not as half an unpacked tree.
    junk_deb = TMP / "notadeb.deb"
    junk_deb.write_bytes(b"nope, not an archive")
    for blob, why in ((b"nope, not an archive", "not a deb"),
                      (b"!<arch>\n" + f"{'control.tar':<16}{'0':<12}{'0':<6}{'0':<6}"
                       f"{'100644':<8}{'4':<10}".encode() + b"`\nhi\n\n", "no data archive")):
        junk_deb.write_bytes(blob)
        try:
            moabile.unpack_deb(junk_deb, TMP / "nowhere")
            raise AssertionError(f"{why}: unpacked anyway")
        except ValueError as exc:
            assert why in str(exc), exc
    assert not (TMP / "nowhere").exists(), "a refused deb left a tree behind"
    junk_deb.unlink()
    print("PASS iproxy's two argument shapes, and a .deb that is not one")

    # An archive off the internet does not get to choose where its files land,
    # and the filter that says so is newer than the python this asks for — so
    # the members are written by name here, and that is what has to hold.
    trap, into = TMP / "trap.deb", TMP / "trap-unpacked"
    inner = io.BytesIO()
    with tarfile.open(fileobj=inner, mode="w") as tar:
        for name, blob in (("../escaped", b"nope"), ("/absolute", b"nope"),
                           ("./var/jb/ok", b"fine")):
            info = tarfile.TarInfo(name)
            info.size = len(blob)
            tar.addfile(info, io.BytesIO(blob))
        link = tarfile.TarInfo("./var/jb/link")
        link.type, link.linkname = tarfile.SYMTYPE, "/etc/passwd"
        tar.addfile(link)
    trap.write_bytes(b"!<arch>\n" + ar_member("data.tar", inner.getvalue()))
    written = moabile.unpack_deb(trap, into)
    # In tar order, with the one that climbs out dropped and the absolute one
    # landed inside the tree rather than at its own name.
    assert written == ["/absolute", "/var/jb/ok"], written
    assert (into / "var/jb/ok").read_bytes() == b"fine", written
    assert not (TMP / "escaped").exists(), "a member climbed out of the tree"
    assert not (into / "var/jb/link").exists(), "a symlink was written"
    assert sorted(p.name for p in into.rglob("*") if p.is_file()) == ["absolute", "ok"], \
        sorted(str(p) for p in into.rglob("*"))
    shutil.rmtree(into, ignore_errors=True)
    trap.unlink()
    print("PASS a deb cannot write outside the directory it is unpacked into")

    # The command line is a door: --help and --version answer without painting
    # a screen, and an argument it has no use for is an error rather than a TUI
    # that leaves you wondering which of the two you got wrong.
    said_out = io.StringIO()
    with contextlib.redirect_stdout(said_out), contextlib.redirect_stderr(io.StringIO()):
        assert moabile.main(["--help"]) == 0 and moabile.main(["-V"]) == 0
        assert moabile.main(["--nope"]) == 2, "an unknown argument was swallowed"
        orig_argv = sys.argv
        try:
            sys.argv = ["moabile", "-V"]
            assert moabile.main() == 0, "main() without arguments should use sys.argv[1:]"
        finally:
            sys.argv = orig_argv
    assert "python3 moabile.py" in said_out.getvalue(), said_out.getvalue()
    assert moabile.VERSION in moabile.USAGE, moabile.USAGE
    print("PASS --help and --version answer, and a stray argument is an error")

    # Anything the three-second poll can say has to be said once and then held:
    # an unguarded write in one of these buries the panel's own record of the
    # work under the same line every few seconds, which is how "no address off
    # the phone" ended up in the log twenty times a minute.
    source = Path(moabile.__file__).read_text()
    lines = source.splitlines()
    polled = {("IosPanel", "stats"), ("IosPanel", "address"), ("IosPanel", "tunnel_up"),
              ("IosPanel", "master_up"), ("AndroidPanel", "stats"),
              ("DevicePanel", "refresh_stats"), ("DevicePanel", "say_stats")}
    seen = set()
    for ast_cls in [n for n in ast.parse(source).body if isinstance(n, ast.ClassDef)]:
        for fn in [n for n in ast_cls.body if isinstance(n, (ast.AsyncFunctionDef, ast.FunctionDef))]:
            if (ast_cls.name, fn.name) not in polled:
                continue
            seen.add((ast_cls.name, fn.name))
            body = "\n".join(lines[fn.lineno - 1:fn.end_lineno])
            if re.search(r"self\.(write|fail)\(", body):
                assert re.search(r"say_once|_said|_shown|_no_ip_tool", body), \
                    f"{ast_cls.name}.{fn.name} says something every poll with nothing holding it"
    assert seen == polled, f"a polled method was renamed: {polled - seen}"
    print("PASS nothing the status poll says can repeat itself")
    print("PASS pure helpers: the parsers, the colours, and nothing written to disk")

    # A device that goes away leaves adb blocked forever; with a poll every few
    # seconds those pile up until the interface stops responding.
    began = time.monotonic()
    rc, out = await moabile.sh("sleep", "30", timeout=0.4)
    assert rc == 124 and "timed out" in out, (rc, out)
    assert time.monotonic() - began < 5, "the timeout did not actually cut it short"
    # `sh -c "curl | xz -d"` used to leave curl running when the timeout fired.
    mark = "9" + "1731"          # built here so no ancestor's command line holds it
    rc, _ = await moabile.sh("sh", "-c", f"sleep {mark} | cat", timeout=0.4)
    assert rc == 124, rc
    await asyncio.sleep(0.3)
    _, out = await moabile.sh("pgrep", "-af", f"[s]leep {mark}")
    listing = out.splitlines()
    # Only the sleep itself counts: shells that merely quote the marker in their
    # own command line match too, which is the same trap as the frida-server one.
    survivors = [ln for ln in listing if ln.split(maxsplit=1)[1:] == [f"sleep {mark}"]]
    assert not survivors, f"the pipeline survived the timeout: {survivors}"
    print("PASS a hung command is killed with its whole process group")

    # No child of sh() gets the interface's stdin: ssh and adb both forward
    # theirs to the far end, so an inherited one reads the keys meant for the
    # app — every three seconds, once per status poll.
    rc, out = await moabile.sh("sh", "-c", "read -r line && echo GOT:$line || echo EOF",
                               timeout=5)
    assert (rc, out.strip()) == (0, "EOF"), (rc, out)
    # And the one that is fed still is: that is how sudo is told a password
    # without it ever appearing in an argument list.
    assert await moabile.sh("cat", feed=b"fed") == (0, "fed"), await moabile.sh("cat", feed=b"fed")
    print("PASS a command gets no stdin unless it is fed one")

    await test_gate()
    await test_vanishing()
    test_controlling_terminal()
    await test_logo_only_where_it_fits()
    await test_hostile_device()
    await test_stress()
    await test_edge_cases()
    await test_audit_regressions()
    await test_audit_round2_regressions()
    await test_audit_round3_regressions()
    await test_audit_round4_regressions()
    await test_audit_round5_regressions()
    await test_audit_round6_regressions()
    await test_audit_round8_regressions()

    app = moabile.MOABile()
    async with app.run_test() as pilot:
        assert await on_screen(pilot, app, moabile.DepsScreen)
        await pilot.press("enter")
        assert await settle(pilot, lambda: bool(app.panels), tries=200), app.panels
        assert app.serials == ["emulator-5554", "emulator-5556"], app.serials
        select(app.query_one("#devices", ListView), "emulator-5556")
        assert await settle(pilot, lambda: len(app.panels) == 2), app.panels
        # A panel is mounted before load() has finished reading the device, and
        # every phase below asserts on what that read found — so wait for the
        # read, not for the panel to merely exist.
        assert await settle(pilot, lambda: all(p.props and p.packages for p in app.panels),
                            tries=200), [(p.serial, bool(p.props)) for p in app.panels]

        # One app for all of them: booting it costs a second each time.
        # They run in this order, and each states what it expects to find.
        await phase_devices(app, pilot)
        await phase_sidebar_cost(app, pilot)
        await phase_keys(app, pilot)
        await phase_tools(app, pilot)
        await phase_scripts(app, pilot)
        await phase_presets(app, pilot)
        await phase_apk(app, pilot)
        await phase_streams(app, pilot)
        await phase_files(app, pilot)
        await phase_resilience(app, pilot)
        await phase_frida_server(app, pilot)
        await phase_ios(app, pilot)
        await phase_ios_login(app, pilot)
        await phase_edge_cases(app, pilot)
        await phase_teardown(app, pilot)

    # Nothing the app started is still running now that it is gone. Every fake
    # carries this run's own directory in its command line and the tunnel holds
    # a real port, so a stray of either kind is a process that outlived the app
    # which spawned it — the one thing this program promises about the machine
    # it runs on, and the one thing no other check here looks at as a whole.
    # Nothing new where the suite was started from either. Everything it
    # writes belongs under its own temporary directory, and a test that points
    # a picker at nowhere in particular is how a checkout collects apks.
    left = sorted({p.name for p in STARTED_IN.iterdir()} - WAS_THERE)
    assert not [n for n in left if not n.startswith(".") and n != "__pycache__"], left

    strays: list[str] = []
    for _ in range(40):
        _, alive = await moabile.sh("pgrep", "-af", str(TMP))
        strays = [ln for ln in alive.splitlines() if ln.strip() and "pgrep" not in ln]
        if not strays and moabile.port_free(moabile.IOS_SSH_PORT):
            break
        await asyncio.sleep(0.1)
    assert not strays, strays
    assert moabile.port_free(moabile.IOS_SSH_PORT), "a usb tunnel outlived the app"
    print("PASS nothing the app started is left running when the app is gone")

if __name__ == "__main__":
    asyncio.run(main())
    # Only on the way out clean: a run that failed leaves its fake tools, logs and
    # staged files where they can be looked at, and a run that passed leaves the
    # machine as it found it — which is what the app under test claims for itself.
    shutil.rmtree(TMP, ignore_errors=True)
    print("all good")

