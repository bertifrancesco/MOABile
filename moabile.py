#!/usr/bin/env python3
"""MOABile — mother of all mobile.

Multi-device TUI for mobile app testing: Android over adb, jailbroken iOS
over usbmux and ssh.

Drives adb, scrcpy, libimobiledevice, iproxy, ioscpy, frida, objection, curl and
xz, which must already be on PATH; the startup screen reports what is missing
and which of the two device families that leaves usable. An iPhone is reached
with libimobiledevice for what needs no cooperation — info, syslog, installing
an ipa — and with ssh down an iproxy tunnel for a shell, the filesystem and
frida-server, authenticated with a password asked for once and kept in memory,
never a key left behind on the phone. Every attached device gets its own
panel with live stats, a log of everything run against it, and a pty for the
tool of the moment, and each panel keeps its own package and frida arguments —
so two devices can be worked in parallel without crossing over. Nothing is
written to disk between runs: what was selected, where the browser was and
which account reaches the phone are a record of the work, and this is a tool
for leaving none of that behind (apart from optional Frida/Objection argument
presets explicitly saved to `$XDG_CONFIG_HOME/moabile/presets.json`). Files move
both ways through a browser showing host and device side by side, and frida
arguments are pointed at a local script or a codeshare project by picking them
off a list.

    python3 moabile.py
"""

from __future__ import annotations

import asyncio
import base64
import contextlib
import csv
import fcntl
import hashlib
import inspect
import io
import ipaddress
import json
import lzma
import os
import plistlib
import pty
import re
import secrets
import shlex
import shutil
import signal
import socket
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import termios
import threading
import time
import weakref
import zipfile
import zlib
from collections import deque
from collections.abc import Callable, Iterable
from html import unescape
from pathlib import Path
from typing import IO, Any, ClassVar, NamedTuple
from urllib.parse import quote

import pyte
from rich.errors import MarkupError
from rich.markup import escape
from rich.style import Style
from rich.text import Text
from textual import events, on, work
from textual.app import App, ComposeResult, ScreenStackError
from textual.binding import Binding, BindingType
from textual.containers import Horizontal, HorizontalScroll, Vertical
from textual.css.query import NoMatches
from textual.geometry import Size
from textual.message import Message
from textual.notifications import SeverityLevel
from textual.screen import ModalScreen, Screen
from textual.strip import Strip
from textual.theme import Theme
from textual.timer import Timer
from textual.widget import Widget
from textual.widgets import (
    Footer,
    Header,
    Input,
    Label,
    ListItem,
    ListView,
    RichLog,
    Static,
)

VERSION = "1.4.0"
# What --help says. There are no options to document: everything this does is
# chosen inside, with the keys. Printed rather than built with argparse, which
# would be a dependency's worth of machinery for a program that takes nothing.
USAGE = f"""moabile {VERSION} — mother of all mobile

A multi-device terminal UI for mobile app testing: android over adb, jailbroken
ios over usbmux and ssh, both at once, each attached device in its own panel.

    moabile  (or python3 moabile.py)

No arguments and no options. What it does is chosen inside: the key bar at the
bottom of the screen holds the commands, and h opens the panel listing all of
them. adb, scrcpy, libimobiledevice, iproxy, ioscpy, frida, objection, curl and
xz have to be on PATH already — the startup screen says which are missing and
which device families that leaves usable.

  -h, --help       this
  -V, --version    the version and nothing else
"""

# The one directory adb can write to on a device with no root, which is where
# anything on its way somewhere else is staged.
ANDROID_TMP = "/data/local/tmp"
ANDROID_SERVER = f"{ANDROID_TMP}/frida-server"
ANDROID_FRIDA_SOCKET = f"{ANDROID_TMP}/re.frida.server"
ABIS = {"arm64-v8a": "arm64", "armeabi-v7a": "arm", "x86_64": "x86_64", "x86": "x86"}
# arm64e devices run the arm64 build: frida publishes no arm64e server.
IOS_ARCHS = {"arm64": "arm64", "arm64e": "arm64", "armv7": "arm", "armv7s": "arm"}
# Every real frida-server is tens of megabytes; anything smaller is a truncated
# download or an error page, and pushing it fails obscurely on the device.
MIN_SERVER_BYTES = 1_000_000
# A stream line longer than this is emitted as-is rather than buffered forever.
MAX_LINE_BYTES = 1_000_000
# adb runs this through `sh -c "<command>"`, so the shell's own command line
# contains the pattern and a plain `pgrep -f frida-server` always matches
# itself. The bracket keeps the literal out of the pattern's own text.
ANDROID_FRIDA_PS = "pgrep -f '[f]rida-server'"
# ps, not pgrep: a jailbroken phone has Darwin's ps, and pkill/pgrep are the
# half that is usually not installed. The whole table, and no grep either: that
# is not on every jailbreak, and one missing tool on the phone read as "nothing
# is running". Filtered on the host instead — frida-server by IosPanel.frida_re
# and the selected app by pid_of(), off the same output, where comm is the
# executable's full path, which is what iOS runs an app as.
IOS_PS = "ps -A -o pid,comm"
# What the app list is asked for, in the order the tool prints them. The
# executable and the path are the two answers that otherwise cost a glob grep
# on the phone — seconds on a phone with a few hundred apps, and nothing at all
# on one with no grep, which is most of them. The command line before
# --attribute has three fixed columns instead, and no way to ask.
IOS_APP_ATTRS = ("CFBundleIdentifier", "CFBundleDisplayName", "CFBundleExecutable", "Path")
IOS_APP_COLUMNS = ("CFBundleIdentifier", "CFBundleVersion", "CFBundleDisplayName")
# What a non-interactive ssh does not put on the PATH. sysctl, vm_stat,
# ifconfig and ps are the phone's own, under /usr/sbin and /usr/bin; grep,
# open and everything else a jailbreak installs live under /var/jb on a
# rootless one. Without this the stats line read ? for the load, the memory
# and the address on every rootless device with nothing to say why — and
# worse, `grep` and `open` came back "not found", which the panel reported as
# a phone that has neither rather than as a PATH this end chose. It goes on
# every command IosPanel.run sends, and inside sudo as well as outside it:
# sudo replaces the PATH it is given with its own secure_path.
IOS_PATH = ("export PATH=$PATH:/usr/sbin:/usr/bin:/sbin:/bin"
            ":/var/jb/usr/sbin:/var/jb/usr/bin:/var/jb/sbin:/var/jb/bin;")
# Status polls between one battery reading and the next. It is a fresh usbmux
# connection each time, for a number that does not move in three seconds.
BATTERY_TICKS = 10
# The first local port an iproxy tunnel is given; one per iOS panel upwards.
IOS_SSH_PORT = 2222
# How long to wait for iproxy to bind that port, in tenths of a second.
TUNNEL_TICKS = 30
# The account a jailbreak leaves reachable, and the password it ships with.
# root is often refused outright ("UNIX authentication refused") while mobile
# answers, and sudo covers the difference.
#
# "alpine" is not a credential and is not anybody's secret: it is the factory
# default OpenSSH password on every jailbroken iPhone, published as such in
# MASTG-TECH-0052 along with the hash it comes from. It is here so the common
# case needs no typing. A phone whose owner changed it — which that same page
# tells you to do — falls straight through to the prompt, and what is typed
# there stays in memory for as long as the panel is open and reaches no file.
IOS_DEFAULT_USER = "mobile"
IOS_DEFAULT_PASSWORD = "alpine"
# What a password prompt looks like, whichever way sshd asks — a fallback for
# when the terminal's own echo setting cannot be read back. It is not always
# the literal "password:": keyboard-interactive puts the account in the middle
# of it, as in "Password for mobile@some-iPhone:".
SSH_PROMPT = r"password[^\n]*:[ \t]*$"
# Tenths of a second to give ssh to authenticate and settle into a master.
SSH_MASTER_TICKS = 150
# Host key checking off and known_hosts nowhere: the far end is a tunnel to
# localhost whose key changes with the phone, so the only thing checking it
# would achieve is a warning nobody can act on.
SSH_LOUD_OPTS = ("-o", "StrictHostKeyChecking=no", "-o", "UserKnownHostsFile=/dev/null",
                 "-o", "ConnectTimeout=5")
# LogLevel=ERROR on top, for the commands whose output goes straight into the
# panel. Not for the one connection that authenticates: there it also swallowed
# the line saying why the phone hung up, which is how a refused login came back
# as "ssh exited without saying why". That one's output goes to a pty nobody
# watches and is shown only when it fails, so it has nothing to be quiet for.
SSH_OPTS = (*SSH_LOUD_OPTS, "-o", "LogLevel=ERROR")
# For the one connection that authenticates. The phone is reached with a
# password and deliberately nothing else, and offering keys is worse than
# pointless: ssh tries every key in ~/.ssh and in the agent first, sshd counts
# each one as a failed attempt, and a handful of them exhausts MaxAuthTries —
# six by default — before it ever asks for a password. That is what
# "Permission denied (publickey,keyboard-interactive)" means when no prompt
# was ever shown. One prompt, so a wrong password fails at once rather than
# spending two more of those tries.
SSH_PASSWORD_OPTS = ("-o", "PubkeyAuthentication=no",
                     "-o", "PreferredAuthentications=keyboard-interactive,password",
                     "-o", "NumberOfPasswordPrompts=1")
# frida-server is ~15 MB per version and architecture, and /tmp is emptied on
# reboot, so it is kept where a cache belongs and survives.
CACHE = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "moabile"
CLIENTS_CACHE = CACHE / "clients"
CONFIG = Path(os.environ.get("XDG_CONFIG_HOME") or Path.home() / ".config") / "moabile"
PRESETS = CONFIG / "presets.json"
CODESHARE = "https://codeshare.frida.re"
# Where every frida-server build comes from, whichever family asks for one.
FRIDA_RELEASES = "https://github.com/frida/frida/releases/download"
# Hits per page in the codeshare browser: two lines each, so this is what its
# list shows without scrolling.
CODESHARE_PAGE = 12
# Rows the app list draws at most. Every row is a widget mount: a hundred cost
# a fifth of a second and five hundred the best part of one, and that is paid
# again on every pause in the filter — so a phone carrying a couple of hundred
# apps froze the field it was being typed into. A dozen rows are visible at a
# time on an ordinary terminal, so this is a long way past what anybody
# scrolls: the rest is what the filter is for, and the head above the list
# says how many there are in all.
PACKAGE_ROWS = 200
FILE_ROWS = 500
# Both themes are this app's own, so the two look like one family and neither
# is at the mercy of what a Textual release does to its built-ins.
#
# The light one is not textual-light, which is white at full brightness with
# saturated accents — a sheet of paper aimed at your face on a terminal you
# have been reading all day. This is paper in a room with the lamp on: a warm
# grey ground rather than white, ink rather than black on top of it, and
# accents desaturated to where they read as colour without glowing.
DARK = Theme(
    name="moabile-dark",
    # Light enough to clear 4.5:1 against the lightest of the three grounds
    # below, the same rule the light theme is built to.
    primary="#5c9fbf",        # headings, borders, the accent on a modal
    secondary="#8499a6",
    accent="#c98a4b",
    foreground="#dcd7cf",
    background="#191a1b",
    surface="#212325",        # modals and the sidebar, a shade off the ground
    panel="#2b2e31",
    success="#6cae6c",
    warning="#d0a44a",
    error="#da7d71",
    dark=True,
)
LIGHT = Theme(
    name="moabile-light",
    # Every one of these is text on one of the three grounds below, so each is
    # dark enough to clear 4.5:1 against the darkest of them — a status colour
    # that reads as colour and not as a smudge is the whole reason the panel
    # uses them.
    primary="#22475a",
    secondary="#39454b",
    accent="#5e3c19",
    foreground="#26241f",     # ink, not #000: black on white is the glare
    background="#cfc9bb",     # the ground, well under the terminal's white
    surface="#c5bfb0",        # modals and the sidebar, a shade off the ground
    panel="#b8b1a0",
    success="#274b2d",
    warning="#553e0d",
    error="#742a21",
    dark=False,
)
# Under every empty-panel message: the key bar holds what the terminal is wide
# enough for, and this is the one key that lists the rest of them.
HELP_HINT = "\n\n[dim]h lists every key[/]"
# What the four keys that work on an app say when none is picked. One sentence
# in one place: four copies of it is four chances for three of them to drift.
NO_APP = "select an app in the sidebar first"
# Dark first: it is the default, and the light one is the only alternative.
KEEP_THEMES = (DARK.name, LIGHT.name)


# The mobile terminal frame with the MOAB bomb emblem and typography.
LOGO = r""".--------------------------------------------------.
| 12:00          (•)  [SYS: ARMED]    5G 100% [||] |
|==================================================|
|                                                  |
|                   _ . - - - . _                  |
|               . '  \  | : |  /  ' .              |
|             /   . - \\:___:// - .   \            |
|            |  /   *  \__*__/  *   \  |           |
|           [==|    --== MOAB ==--   |==]          |
|            |  \   *  /  *  \  *   /  |           |
|             \   ' - //:===:\\ - '   /            |
|               ' . _/  | : |  \_ . '              |
|                   )   | : |   (                  |
|                  (    | : |    )                 |
|                 /   .' ___ '.   \                |
|               /  . ' (_____) ' .  \              |
|             '======================='            |
|                                                  |
|       __  __   ___    _     ____  _ _            |
|      |  \/  | / _ \  / \   | __ )(_) | ___       |
|      | |\/| || | | |/ _ \  |  _ \| | |/ _ \      |
|      | |  | || |_| / ___ \ | |_) ) | |  __/      |
|      |_|  |_| \___/_/   \_\|____/|_|_|\___|      |
|                                                  |
|            >> mother of all mobile <<            |
|                                                  |
|==================================================|
|                      [ === ]                     |
'--------------------------------------------------'"""
# How long it stays before it takes itself off.
LOGO_SECONDS = 1.2
LOGO_ROWS = LOGO.count("\n") + 1
LOGO_COLS = max(len(line) for line in LOGO.splitlines())


def modal_css(name: str, max_width: int, max_height: int = 0) -> str:
    """The frame every modal in here wears: centred, a round accent border on
    the surface colour, and a share of the screen with a ceiling — so a narrow
    terminal still gets a popup rather than a full-screen page.

    Spelled out per class on purpose. Textual registers a screen's stylesheet
    scoped to the class being pushed, so a CSS attribute inherited from a base
    class styles nothing at all: that is how the frida argument screen used to
    open unstyled unless some other screen had been shown before it.
    """
    size = f"height: 86%; max-height: {max_height};" if max_height else "height: auto;"
    return (f"{name} {{ align: center middle; }}\n"
            f"{name} #box {{ width: 84%; max-width: {max_width}; {size}"
            f" border: round $accent; background: $surface; padding: 1 2; }}\n"
            f"{name} ListItem {{ background: transparent; color: $foreground; padding: 0 1; }}\n"
            f"{name} ListItem:hover {{ background: $panel; color: $foreground; }}\n"
            f"{name} ListItem.-highlight, {name} ListItem.-selected {{\n"
            f"    background: $panel; color: $foreground;\n}}\n"
            f"{name} ListView:focus > ListItem.-highlight,\n"
            f"{name} ListView:focus > ListItem.-selected {{\n"
            f"    background: $accent; color: $background;\n}}\n"
            f"{name} ListView:focus > ListItem.-highlight Label,\n"
            f"{name} ListView:focus > ListItem.-selected Label {{\n"
            f"    color: $background; text-style: bold;\n}}\n"
            f"{name} ListItem.-dir Label {{\n"
            f"    color: $primary; text-style: bold;\n}}\n"
            f"{name} ListView:focus > ListItem.-highlight.-dir Label,\n"
            f"{name} ListView:focus > ListItem.-selected.-dir Label {{\n"
            f"    color: $background; text-style: bold;\n}}\n")


class Tool(NamedTuple):
    name: str
    why: str        # what it is for, without naming the family: that has a column
    source: str     # the upstream project, when the binary name is not it already
    family: str = ""            # "" is needed whatever the device is
    flag: str = "--version"     # how this one is asked, where that is not it
    version: str = ""
    present: bool = False


# Grouped by what they drive: the core tools are needed either way, and each
# family is usable on its own — an Android-only machine has no reason to
# install libimobiledevice to get past the startup screen.
# No install commands here: which package manager the host has and what it
# calls a package both depend on the distribution and both drift. Each row
# names the upstream project instead, and only where that is not the binary
# name already.
DEPS = [
    Tool("frida", "instrumentation, and its version", "frida-tools"),
    # objection is a click program with subcommands and no --version option:
    # asked for one it answers "No such option" and exits 2.
    Tool("objection", "exploration REPL", "", flag="version"),
    Tool("curl", "fetch frida-server and codeshare", ""),
    Tool("xz", "unpack frida-server", "XZ Utils"),
    Tool("adb", "device control", "android platform-tools", "android"),
    Tool("scrcpy", "screen mirroring", "", "android"),
    Tool("idevice_id", "device discovery, info and syslog", "libimobiledevice", "ios"),
    Tool("ideviceinstaller", "ipa install and app list", "", "ios"),
    Tool("iproxy", "ssh tunnel over usb", "libusbmuxd", "ios"),
    Tool("ssh", "shell, filesystem and frida-server", "OpenSSH", "ios"),
    Tool("ioscpy", "screen mirroring", "github.com/lautarovculic/ioscpy", "ios"),
]


FAMILIES = ("android", "ios")


def safe_killpg(pid: Any, sig: int, *, own_group: bool = False) -> None:
    """Send a signal to the process group of pid, guarding against invalid PIDs
    and never signaling our own process group.
    """
    if not isinstance(pid, int) or isinstance(pid, bool) or pid <= 1 or pid == os.getpid():
        return
    try:
        pgid = os.getpgid(pid)
    except ProcessLookupError:
        if own_group and pid != os.getpgrp():
            with contextlib.suppress(ProcessLookupError, OSError):
                os.killpg(pid, sig)
        return
    except OSError:
        return
    with contextlib.suppress(ProcessLookupError, OSError):
        if pgid <= 1 or pgid == os.getpgrp() or pgid == os.getpid():
            os.kill(pid, sig)
            return
        os.killpg(pgid, sig)


async def _nothing() -> tuple[int, str]:
    """Stand in for a command a missing toolchain means there is no point running."""
    return 0, ""


async def sh(*cmd: str, timeout: float = 15, feed: bytes = b"") -> tuple[int, str]:
    """Run a command, returning (exit code, combined output).

    Always with a deadline: a device that goes away mid-command leaves adb
    blocked forever, and with a status poll every few seconds those pile up
    until the interface stops responding. `feed` goes to its stdin, which is
    how sudo is given a password without it ever appearing in an argument
    list — anyone on the machine can read one of those out of `ps`.

    Nothing else gets a stdin at all. `ssh host cmd` and `adb shell cmd` both
    forward theirs to the far end, so a child inheriting this process's would
    be reading the keystrokes meant for the interface — and the status poll
    starts one every three seconds.
    """
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdin=asyncio.subprocess.PIPE if feed else asyncio.subprocess.DEVNULL,
            stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT,
            start_new_session=True,
        )
    except OSError as exc:                 # missing, not executable, no fork
        return 127, f"{cmd[0]}: {exc.strerror or exc}"
    try:
        out, _ = await asyncio.wait_for(proc.communicate(feed or None), timeout)
    except (asyncio.TimeoutError, TimeoutError):
        # The whole group: `sh -c "curl | xz -d"` leaves curl running otherwise.
        safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
        await proc.wait()
        return 124, f"{' '.join(cmd)}: timed out after {timeout:g}s"
    except BaseException:
        safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
        with contextlib.suppress(ProcessLookupError, OSError):
            await proc.wait()
        raise
    return proc.returncode or 0, out.decode(errors="replace")


_HELP: dict[tuple[str, str], bool] = {}
_CLIENT_LOCKS: weakref.WeakValueDictionary[str, asyncio.Lock] = (
    weakref.WeakValueDictionary()
)
_DOWNLOAD_LOCKS: weakref.WeakValueDictionary[Path, asyncio.Lock] = (
    weakref.WeakValueDictionary()
)
_ACTIVE_FRIDA_VERSIONS: dict[str, int] = {}


async def help_has(tool: str, needle: str) -> bool:
    """Whether a tool's own help mentions needle, asked once per tool.

    Every libimobiledevice CLI in here changed its arguments between releases,
    and guessing wrong fails as a usage dump or a refused connection with
    nothing saying why. Reading the help once is cheaper than either.
    """
    key = (tool, needle)
    if key not in _HELP:
        rc, out = await sh(tool, "--help", timeout=5)
        if rc in (124, 127):
            return False
        _HELP[key] = needle in out
    return _HELP[key]


def client_venv_dir(ver: str) -> Path:
    return CLIENTS_CACHE / f"frida-{ver}"


def client_frida_bin(ver: str) -> Path:
    return client_venv_dir(ver) / "bin" / "frida"


def client_objection_bin(ver: str) -> Path:
    return client_venv_dir(ver) / "bin" / "objection"


def client_venv_ready(ver: str) -> bool:
    return (client_venv_dir(ver) / ".ready").is_file() and client_frida_bin(ver).exists()


async def purge_all_client_venvs(
    skip_versions: Iterable[str] | Callable[[], Iterable[str]] = (),
) -> int:
    if not CLIENTS_CACHE.is_dir():
        return 0
    try:
        dirs = [
            d for d in CLIENTS_CACHE.iterdir()
            if d.is_dir() and not d.is_symlink() and d.name.startswith("frida-")
        ]
    except OSError:
        return 0
    static_skip: set[str] | None = (
        None if callable(skip_versions) else {v for v in skip_versions if v}
    )

    def _is_skipped(v: str) -> bool:
        return v in (skip_versions() if callable(skip_versions) else (static_skip or ()))

    removed = 0
    for d in dirs:
        ver = d.name.removeprefix("frida-")
        if _is_skipped(ver):
            continue
        if (existing := _CLIENT_LOCKS.get(ver)) is not None and existing.locked():
            continue
        lock = _CLIENT_LOCKS.setdefault(ver, asyncio.Lock())
        async with lock:
            if _ACTIVE_FRIDA_VERSIONS.get(ver, 0) > 0 or _is_skipped(ver):
                continue
            if d.exists():
                await asyncio.to_thread(shutil.rmtree, d, ignore_errors=True)
                if not d.exists():
                    removed += 1
    return removed


def _pip_install_cmd(vdir: Path) -> list[str]:
    if shutil.which("uv") is not None:
        return ["uv", "pip", "install", "--python", str(vdir / "bin" / "python")]
    return [str(vdir / "bin" / "pip"), "install"]


async def ensure_client_venv(ver: str, log_fn: Callable[[str], None] | None = None) -> Path | None:
    """Ensure a virtualenv with frida==ver (and frida-tools, objection) exists.

    Uses uv if available on PATH, otherwise falls back to standard python3 -m venv.
    """
    lock = _CLIENT_LOCKS.setdefault(ver, asyncio.Lock())
    async with lock:
        return await _ensure_client_venv_locked(ver, log_fn)


async def ensure_client_objection(
    ver: str, log_fn: Callable[[str], None] | None = None,
) -> Path | None:
    """Install objection into an existing frida client virtualenv if missing."""
    lock = _CLIENT_LOCKS.setdefault(ver, asyncio.Lock())
    async with lock:
        obj_bin = client_objection_bin(ver)
        if client_venv_ready(ver) and obj_bin.exists():
            return obj_bin
        vdir = client_venv_dir(ver)
        frida_bin = client_frida_bin(ver)
        if not client_venv_ready(ver):
            return None
        pip_base = _pip_install_cmd(vdir)
        rc, out = await sh(str(frida_bin), "--version", timeout=10)
        pin = m.group() if rc == 0 and (m := re.search(r"\d+(?:\.\d+)+", out)) else ver
        rc, out = await sh(*pip_base, f"frida=={pin}", "frida-tools", "objection", timeout=300)
        if rc != 0 or not obj_bin.exists():
            if log_fn:
                log_fn(
                    f"[red]failed to install objection for frida {escape(ver)}: "
                    f"{escape(out.strip())}[/]"
                )
            return None
        return obj_bin


async def _ensure_client_venv_locked(
    ver: str, log_fn: Callable[[str], None] | None = None,
) -> Path | None:
    vdir = client_venv_dir(ver)
    frida_bin = client_frida_bin(ver)
    if client_venv_ready(ver):
        return frida_bin

    safe_ver = escape(ver)
    if log_fn:
        log_fn(f"client  [cyan]setting up client environment for frida {safe_ver}...[/]")
    try:
        vdir.parent.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        if log_fn:
            log_fn(f"[red]cannot create cache dir {escape(str(vdir.parent))}: {escape(str(exc))}")
        return None

    try:
        with contextlib.suppress(OSError):
            (vdir / ".ready").unlink(missing_ok=True)
        has_uv = shutil.which("uv") is not None
        if has_uv:
            rc, out = await sh("uv", "venv", "--clear", str(vdir), timeout=60)
        else:
            rc, out = await sh(sys.executable, "-m", "venv", "--clear", str(vdir), timeout=60)
        pip_base = _pip_install_cmd(vdir)

        if rc != 0:
            if log_fn:
                prefix = "uv venv" if has_uv else "venv creation"
                log_fn(f"[red]{prefix} failed: {escape(out.strip())}")
            await asyncio.to_thread(shutil.rmtree, vdir, ignore_errors=True)
            return None

        async def run_pip(pkgs: list[str]) -> tuple[int, str]:
            return await sh(*pip_base, *pkgs, timeout=300)

        parts = ver.split(".")
        major = parts[0]
        minor = parts[1] if len(parts) > 1 else "0"

        candidates: list[list[str]] = [
            [f"frida=={ver}", "frida-tools", "objection"],
            [f"frida=={ver}", "frida-tools"],
        ]
        if major.isascii() and major.isdigit() and minor.isascii() and minor.isdigit():
            candidates.append([f"frida>={ver},<{major}.{int(minor)+1}.0", "frida-tools"])
            candidates.append([f"frida>={ver},<{int(major)+1}.0.0", "frida-tools"])

        last_err = ""
        installed = False
        failed: dict[tuple[str, ...], str] = {}
        for pkgs in candidates:
            rc, out = await run_pip(pkgs)
            if rc == 0:
                installed = True
                if "objection" not in pkgs:
                    obj_pkgs = [*pkgs, "objection"]
                    if (prior := failed.get(tuple(obj_pkgs))) is not None:
                        if log_fn:
                            log_fn(f"[yellow]objection install skipped: {escape(prior)}[/]")
                    else:
                        obj_rc, obj_out = await run_pip(obj_pkgs)
                        if obj_rc != 0 and log_fn:
                            msg = escape(obj_out.strip())
                            log_fn(f"[yellow]objection install skipped: {msg}[/]")
                break
            last_err = out.strip()
            failed[tuple(pkgs)] = last_err

        if not installed or not frida_bin.exists():
            if log_fn:
                log_fn(f"[red]failed to install frida {safe_ver} client: {escape(last_err)}")
            await asyncio.to_thread(shutil.rmtree, vdir, ignore_errors=True)
            return None

        try:
            (vdir / ".ready").write_text(f"{ver}\n")
        except OSError as exc:
            if log_fn:
                log_fn(
                    f"[red]failed to finalize frida {safe_ver} client:"
                    f" {escape(exc.strerror or str(exc))}"
                )
            await asyncio.to_thread(shutil.rmtree, vdir, ignore_errors=True)
            return None
        if log_fn:
            log_fn(f"client  [green]frida {safe_ver} client ready in {escape(vdir.name)}[/]")
        return frida_bin
    except BaseException:
        shutil.rmtree(vdir, ignore_errors=True)
        raise


def port_free(port: int) -> bool:
    """Whether a local port can be bound right now.

    iproxy exits the moment its port is taken, so a tunnel left behind by a
    crash, or one started by hand, used to make the same dead port be retried
    every three seconds forever. No SO_REUSEADDR on purpose: a port still in
    TIME_WAIT reads as busy here, which costs one port number and is never
    wrong.
    """
    with socket.socket() as probe:
        try:
            probe.bind(("127.0.0.1", port))
        except OSError:
            return False
    return True


def port_listening(port: int) -> bool:
    """Whether something is already accepting connections on a local port.

    Asked by connecting, never by binding — which is the whole reason this is
    not `not port_free(port)`. The wait for iproxy to come up runs every tenth
    of a second on the very port iproxy is in the middle of binding, and a
    probe that binds it, even for the instant it takes to fail, takes it away
    from iproxy: that is how a tunnel of ours came back as "iproxy exited at
    once on port 2222", telling whoever was at the keyboard to go and unlock a
    phone that had nothing to do with it.

    A connect costs iproxy one channel it opens to the phone and finds empty,
    once per tunnel, and ssh opens a real one a moment later anyway.
    """
    with socket.socket() as probe:
        probe.settimeout(0.2)
        return probe.connect_ex(("127.0.0.1", port)) == 0


async def iproxy_argv(port: int, udid: str) -> list[str]:
    """iproxy's own argument order, which libusbmuxd 2.0 changed.

    Old: `iproxy LOCAL DEVICE [UDID]`. New: `iproxy LOCAL:DEVICE -u UDID`.
    """
    if await help_has("iproxy", "--udid"):
        return ["iproxy", f"{port}:22", "-u", udid]
    return ["iproxy", str(port), "22", udid]


async def installer_takes_commands() -> bool:
    """True where ideviceinstaller takes `install`/`list` rather than -i/-l."""
    return not await help_has("ideviceinstaller", "--install")


def ios_memory(lines: list[str]) -> str:
    """Used and total memory out of `sysctl -n hw.memsize` plus `vm_stat`.

    vm_stat counts pages and names the page size in its own header, which is
    16 KiB on every device this runs on and 4 KiB on the older ones — so the
    number is read, not assumed.
    """
    text = "\n".join(lines)
    total = next(
        (int(tok) for tok in text.split() if tok.isascii() and tok.isdigit() and len(tok) > 8),
        0,
    )
    page = int(m.group(1)) if (m := re.search(r"page size of (\d+)", text)) else 4096
    free = sum(int(m) for m in re.findall(r"^Pages (?:free|inactive|speculative):\s+(\d+)",
                                          text, re.MULTILINE))
    if not total:
        return "?"
    used = max(0, total - free * page)
    return f"{used / 1e9:.1f}/{total / 1e9:.1f} GB"


def first(s: dict[str, list[str]], key: str, pattern: str = r"(.+)") -> str | None:
    """The first capture of pattern in a section of a batched command's output."""
    return next((m.group(1) for line in s.get(key, []) if (m := re.search(pattern, line))), None)


def mac_key(mac: str) -> str:
    """A MAC address in one shape, so two spellings of it compare equal.

    arp on macOS drops the leading zero of an octet — "a:bb:c:dd:ee:ff" — and
    lockdownd never does, so the two never matched as written. Padded rather
    than stripped: "a" and "aa" are different octets, and stripping made them
    the same string.
    """
    return ":".join((part.lstrip("0") or "0").rjust(2, "0")
                    for part in re.split(r"[:-]", mac.strip().lower()))


def short_serial(serial: str) -> str:
    """A serial cut to the sidebar's column, in the middle rather than the end.

    An iOS udid is forty characters and the column is fifteen — and the ends
    are what tells two of them apart, so the middle is what goes. Fifteen
    because the row around it is a mark, a space, two spaces and fourteen
    characters of the device's own name: thirty-three, which is the sidebar.

    Every place a serial is shortened uses this: the sidebar row, the panel
    border and the file browser's column heading. It was three different cuts,
    two of them off the front — which on a udid drops the only characters that
    tell one phone from the next. An android serial is short enough to come
    back whole.
    """
    return serial if len(serial) <= 15 else f"{serial[:10]}…{serial[-4:]}"


def is_package(ident: str) -> bool:
    """Whether what the device called an app is a name and not a path.

    Both families read the app list off the device, and both then put what
    they read into a path on this machine: e saves the apk or the ipa under
    it. A device is not ours to trust — an identifier carrying a slash, or a
    .., would land that file somewhere the directory picker never named — and
    no bundle id has either in it. The same reasoning as the codeshare slug,
    which is filtered where it is parsed because it ends up in an argument
    list. Nor can one open with a dash, for that same reason: an app named
    `-l` would reach frida as a flag. The dot is what the header row of the
    ios app list fails, and what every real identifier on both families has.
    """
    return bool(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", ident)) \
        and "." in ident and ".." not in ident


def _valid_serial(serial: str) -> bool:
    return bool(re.fullmatch(r"[A-Za-z0-9._:@-]+", serial)) and not serial.startswith("-")


def _parse_ssh_host(host: str) -> str | None:
    """Validate an SSH host/IP, unwrapping bracketed IPv6 literals for ssh."""
    if host.startswith("[") and host.endswith("]"):
        try:
            addr = ipaddress.IPv6Address(host[1:-1])
        except ValueError:
            return None
        if addr.scope_id is not None and not re.fullmatch(r"[A-Za-z0-9._-]+", addr.scope_id):
            return None
        return str(addr)
    if re.fullmatch(r"[A-Za-z0-9._-]+", host) and not host.startswith("-"):
        return host
    return None


def pid_of(lines: list[str], exe: str, bundle: str = "") -> str | None:
    """The pid running `exe` (inside `bundle` if known), out of `ps -o pid,comm` lines.

    The executable's own path and nothing shorter: an app called Target is not
    the TargetHelper beside it, and a name matched anywhere in the line found
    the pid of whatever had it as an argument. Where a bundle path is known,
    the match is pinned to that directory so that two apps sharing an executable
    name (such as a release build and a beta build of the same app) do not
    read as the same process.
    """
    if not exe:
        return None
    if bundle:
        b = bundle.removeprefix("/private").rstrip("/")
        b_clean = b.removeprefix("/var/jb")
        pat = rf"\s*(\d+)\s+(?:/private)?(?:/var/jb)?{re.escape(b_clean)}/{re.escape(exe)}$"
        return next((m.group(1) for line in lines if (m := re.match(pat, line.rstrip()))), None)
    return next((m.group(1) for line in lines
                 if (m := re.match(rf"\s*(\d+)\s+/.*/{re.escape(exe)}$", line.rstrip()))),
                None)


def unpack_deb(deb: Path, into: Path) -> list[str]:
    """Unpack a .deb's payload under `into`, returning the paths it wrote.

    Written out rather than shelling out to dpkg-deb or bsdtar, neither of
    which is on every host: a .deb is an `ar` archive — a magic number and a
    table of fixed-width headers — whose payload member is a tar that the
    standard library already reads.

    Members are written by name rather than handed to extractall(): an archive
    off the internet does not get to choose where its files land, and the
    filter that says so is newer than the python this asks for.
    """
    blob = deb.read_bytes()
    if not blob.startswith(b"!<arch>\n"):
        raise ValueError(f"{deb.name}: not a deb")
    at = 8
    while at + 60 <= len(blob):
        name = blob[at:at + 16].decode(errors="replace").strip().rstrip("/")
        size = int(blob[at + 48:at + 58].decode(errors="replace").strip() or 0)
        at += 60
        if size < 0 or at + size > len(blob):
            raise ValueError(f"{deb.name}: invalid ar member size")
        if not name.startswith("data.tar"):
            at += size + size % 2
            continue
        written = []
        into.mkdir(parents=True, exist_ok=True)
        root = into.resolve()
        try:
            with tarfile.open(fileobj=io.BytesIO(blob[at:at + size])) as tar:
                for member in tar.getmembers():
                    parts = [p for p in member.name.split("/") if p not in ("", ".")]
                    if not parts or not member.isfile() or ".." in parts:
                        continue
                    out = into.joinpath(*parts)
                    if not out.parent.resolve().is_relative_to(root):
                        continue
                    out.parent.mkdir(parents=True, exist_ok=True)
                    if out.is_symlink():
                        continue
                    source = tar.extractfile(member)
                    if source is None:
                        continue
                    with source, out.open("wb") as sink:
                        shutil.copyfileobj(source, sink)
                    written.append("/" + "/".join(parts))
        except (EOFError, lzma.LZMAError, zlib.error) as exc:
            raise ValueError(f"{deb.name}: corrupt data archive: {exc}") from exc
        return written
    raise ValueError(f"{deb.name}: no data archive inside")


def _safe_sym_target(path: Path, root: Path) -> bool:
    """True when symlink path resolves inside root without symlink loops."""
    try:
        if not path.resolve().is_relative_to(root):
            return False
        try:
            path.resolve(strict=True)
        except FileNotFoundError:
            pass
        return True
    except (OSError, RuntimeError):
        return False


def _extract_tar_safe(tar: tarfile.TarFile, dest: Path) -> None:
    """Safely extract tar stream into dest, keeping intra-root relative symlinks."""
    dest.mkdir(parents=True, exist_ok=True)
    root = dest.resolve()
    symlinks: list[Path] = []
    extracted_files: set[Path] = set()
    bad_sym: str | None = None
    try:
        for member in tar:
            raw_parts = member.name.split("/")
            if member.name.startswith("/") or ".." in raw_parts:
                raise ValueError(f"unsafe tar path: {member.name}")
            parts = [p for p in raw_parts if p not in ("", ".")]
            if not parts:
                continue
            out = dest.joinpath(*parts)
            if not out.parent.resolve().is_relative_to(root) or any(
                dest.joinpath(*parts[:i]).is_symlink() for i in range(1, len(parts))
            ):
                raise ValueError(f"unsafe tar target: {member.name}")
            if member.isdir():
                if out.exists() and not out.is_dir() and not out.is_symlink():
                    raise ValueError(f"cannot overwrite file with directory: {member.name}")
                if not out.is_symlink():
                    out.mkdir(parents=True, exist_ok=True)
            elif member.isfile():
                if out.is_dir() and not out.is_symlink():
                    raise ValueError(f"cannot overwrite directory with file: {member.name}")
                out.parent.mkdir(parents=True, exist_ok=True)
                if src := tar.extractfile(member):
                    tmp_path: Path | None = None
                    try:
                        fd, tmp_name = tempfile.mkstemp(
                            prefix=".moabile-tar-", suffix=".part", dir=out.parent,
                        )
                        tmp_path = Path(tmp_name)
                        with src, os.fdopen(fd, "wb") as sink:
                            shutil.copyfileobj(src, sink)
                        with contextlib.suppress(OSError):
                            os.chmod(tmp_path, member.mode & 0o777)
                        os.replace(tmp_path, out)
                        tmp_path = None
                        extracted_files.add(out)
                    finally:
                        if tmp_path is not None:
                            with contextlib.suppress(OSError):
                                tmp_path.unlink(missing_ok=True)
            elif member.islnk():
                link_raw = member.linkname
                link_raw_parts = link_raw.split("/")
                link_parts = [p for p in link_raw_parts if p not in ("", ".")]
                if (
                    not link_raw
                    or link_raw.startswith("/")
                    or ".." in link_raw_parts
                    or not link_parts
                ):
                    raise ValueError(f"unsafe tar hardlink: {member.name}")
                target_path = dest.joinpath(*link_parts)
                if (
                    any(
                        dest.joinpath(*link_parts[:i]).is_symlink()
                        for i in range(1, len(link_parts) + 1)
                    )
                    or not target_path.resolve().is_relative_to(root)
                    or not target_path.is_file()
                    or target_path not in extracted_files
                ):
                    raise ValueError(f"unsafe tar hardlink: {member.name}")
                if out == target_path:
                    continue
                if out.is_dir() and not out.is_symlink():
                    raise ValueError(f"cannot overwrite directory with link: {member.name}")
                out.parent.mkdir(parents=True, exist_ok=True)
                if out.is_symlink() or out.is_file():
                    out.unlink()
                try:
                    os.link(target_path, out)
                except OSError:
                    shutil.copy2(target_path, out)
                extracted_files.add(out)
            elif member.issym():
                target = member.linkname
                if not target or target.startswith("/") or not _safe_sym_target(
                    out.parent.resolve() / target, root,
                ):
                    continue
                if out.is_dir() and not out.is_symlink():
                    raise ValueError(f"cannot overwrite directory with symlink: {member.name}")
                out.parent.mkdir(parents=True, exist_ok=True)
                if out.is_symlink() or out.is_file():
                    out.unlink()
                    extracted_files.discard(out)
                os.symlink(target, out)
                symlinks.append(out)
    finally:
        for sym in symlinks:
            if sym.is_symlink() and not _safe_sym_target(sym, root):
                sym.unlink(missing_ok=True)
                bad_sym = bad_sym or sym.name
    if bad_sym is not None:
        raise ValueError(f"unsafe tar symlink: {bad_sym}")


def _pull_tar_stream(
    argv: list[str],
    feed: bytes,
    dest: Path,
    timeout: float,
    holder: list[subprocess.Popen[bytes]],
) -> tuple[int, str]:
    """Run ssh tar stream into _extract_tar_safe, checking both tar and ssh exit status."""
    deadline = time.monotonic() + timeout
    try:
        proc = subprocess.Popen(
            argv,
            stdin=subprocess.PIPE if feed else subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
    except OSError as exc:
        return 1, f"{argv[0]}: {exc.strerror or exc}"
    holder.append(proc)
    state_lock = threading.Lock()
    done = False
    timed_out = False

    def kill_on_timeout() -> None:
        nonlocal timed_out
        with state_lock:
            if done or proc.poll() is not None:
                return
            timed_out = True
            safe_killpg(proc.pid, signal.SIGKILL, own_group=True)

    timer = threading.Timer(timeout, kill_on_timeout)
    timer.start()
    err_buf = bytearray()
    err_lock = threading.Lock()

    def drain_stderr() -> None:
        assert proc.stderr is not None
        try:
            while chunk := proc.stderr.read(4096):
                with err_lock:
                    if (room := 65536 - len(err_buf)) > 0:
                        err_buf.extend(chunk[:room])
        finally:
            with contextlib.suppress(OSError):
                proc.stderr.close()

    err_thread = threading.Thread(target=drain_stderr, daemon=True)
    err_thread.start()
    if feed and proc.stdin is not None:
        with contextlib.suppress(BrokenPipeError, OSError):
            proc.stdin.write(feed)
            proc.stdin.flush()
        with contextlib.suppress(OSError):
            proc.stdin.close()
    extract_err = ""
    assert proc.stdout is not None
    try:
        with tarfile.open(fileobj=proc.stdout, mode="r|*") as tar:
            _extract_tar_safe(tar, dest)
    except (tarfile.TarError, ValueError, OSError) as exc:
        extract_err = str(exc)
        safe_killpg(proc.pid, signal.SIGKILL, own_group=True)
    finally:
        with contextlib.suppress(OSError):
            proc.stdout.close()
    with state_lock:
        done = True
    timer.cancel()
    try:
        rc = proc.wait(timeout=max(0.1, deadline - time.monotonic()))
    except subprocess.TimeoutExpired:
        with state_lock:
            timed_out = True
            safe_killpg(proc.pid, signal.SIGKILL, own_group=True)
        rc = proc.wait()
    err_thread.join(timeout=1.0)
    with err_lock:
        err_msg = bytes(err_buf).decode(errors="replace").strip()
    if timed_out:
        return 1, f"pull timed out after {timeout:g}s"
    if extract_err:
        return 1, f"{extract_err}: {err_msg}" if err_msg else extract_err
    if rc != 0:
        return 1, err_msg or "pull failed"
    return 0, ""


def _zip_dir_preserving_symlinks(staged: Path, dest_zip: Path) -> None:
    """Create a zip archive from staged without dereferencing symlinks."""
    with zipfile.ZipFile(dest_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for root_str, dirnames, filenames in os.walk(staged, followlinks=False):
            root = Path(root_str)
            if not dirnames and not filenames and root != staged:
                rel_dir = root.relative_to(staged).as_posix() + "/"
                zi = zipfile.ZipInfo(rel_dir)
                zi.create_system = 3
                zi.external_attr = (stat.S_IFDIR | 0o755) << 16
                zf.writestr(zi, b"")
            for name in (*dirnames, *filenames):
                full = root / name
                rel = full.relative_to(staged).as_posix()
                if full.is_symlink():
                    zi = zipfile.ZipInfo(rel)
                    zi.create_system = 3
                    zi.external_attr = (stat.S_IFLNK | 0o777) << 16
                    zf.writestr(zi, os.readlink(full))
                elif full.is_file():
                    zf.write(full, rel)


def last_line(text: str) -> str:
    """The last thing a command said, for reporting it in one line."""
    return text.strip().splitlines()[-1].strip() if text.strip() else ""


def not_there(out: str) -> bool:
    """Whether what a device said is "that command is not on me".

    A jailbreak ships half a userland and every shell words it differently —
    "sh: open: not found", "command not found", an exec answering "No such
    file or directory". None of it is a failure worth putting on screen: a
    tool the phone has not got is a fallback to take, not an error to report,
    and the shell's own wording tells whoever is at the keyboard nothing they
    can act on.
    """
    return bool(re.search(r"not found|No such file", out, re.IGNORECASE))


def echo_off(fd: int) -> bool:
    """Whether the far end of this pty has stopped echoing what is typed.

    Which is a program saying it is about to read a secret. A pty master can
    read back the settings the program put on its own end, so this is the one
    signal that does not depend on how the question happens to be worded.
    """
    with contextlib.suppress(OSError, ValueError, termios.error):
        return not termios.tcgetattr(fd)[3] & termios.ECHO
    return False


def sections(out: str) -> dict[str, list[str]]:
    """Split the output of a batched shell command on its @marker lines."""
    result: dict[str, list[str]] = {}
    current: list[str] | None = None
    for line in out.splitlines():
        line = line.rstrip("\r")
        if line.startswith("@"):
            current = result.setdefault(line[1:], [])
        elif current is not None:
            current.append(line)
    return result


# pyte names colours the way DEC did; Rich does not know "brown" or "brightblue".
PYTE_COLORS = {
    "black": "black", "red": "red", "green": "green", "brown": "yellow",
    "blue": "blue", "magenta": "magenta", "cyan": "cyan", "white": "white",
    "brightblack": "bright_black", "brightred": "bright_red",
    "brightgreen": "bright_green", "brightbrown": "bright_yellow",
    "brightblue": "bright_blue", "brightmagenta": "bright_magenta",
    "brightcyan": "bright_cyan", "brightwhite": "bright_white",
}

# Textual key names -> the bytes a terminal would send.
KEYS = {
    "enter": b"\r", "tab": b"\t", "backspace": b"\x7f", "escape": b"\x1b",
    "up": b"\x1b[A", "down": b"\x1b[B", "right": b"\x1b[C", "left": b"\x1b[D",
    "home": b"\x1b[H", "end": b"\x1b[F", "delete": b"\x1b[3~",
    "pageup": b"\x1b[5~", "pagedown": b"\x1b[6~", "space": b" ",
    "shift+tab": b"\x1b[Z",
}


def pyte_color(name: str) -> str | None:
    if name == "default":
        return None
    return PYTE_COLORS.get(name) or (f"#{name}" if re.fullmatch(r"[0-9a-fA-F]{6}", name) else None)


def _pane_on_divider(pane: TerminalPane | StreamPane, event: events.MouseEvent) -> bool:
    return pane.running and pane.content_offset.y > 0 and 0 <= event.y < pane.content_offset.y


def _clear_pane_resize(pane: TerminalPane | StreamPane) -> None:
    if pane._resizing:
        with contextlib.suppress(Exception):
            pane.release_mouse()
        pane._resizing = False
    pane.set_class(False, "-resizing")
    pane.set_class(False, "-hover-divider")


def _begin_pane_resize(pane: TerminalPane | StreamPane, event: events.MouseDown) -> bool:
    if not _pane_on_divider(pane, event):
        return False
    pane._resizing = True
    pane.set_class(True, "-resizing")
    with contextlib.suppress(Exception):
        pane.capture_mouse()
    event.stop()
    event.prevent_default()
    return True


def _move_pane_resize(pane: TerminalPane | StreamPane, event: events.MouseMove) -> bool:
    if not pane._resizing:
        return False
    pane.panel._resize_pane_to(pane, event.screen_y)
    event.stop()
    event.prevent_default()
    return True


def _end_pane_resize(pane: TerminalPane | StreamPane, event: events.MouseUp) -> bool:
    if not pane._resizing:
        return False
    with contextlib.suppress(Exception):
        pane.release_mouse()
    pane._resizing = False
    pane.set_class(False, "-resizing")
    pane.set_class(_pane_on_divider(pane, event), "-hover-divider")
    event.stop()
    event.prevent_default()
    return True


class _SelectMixin:
    """Shared mouse text-selection state and copy-on-select behavior."""

    selection_start: tuple[int, int] | None = None
    selection_end: tuple[int, int] | None = None
    _selecting: bool = False

    @property
    def has_selection(self) -> bool:
        return (
            self.selection_start is not None
            and self.selection_end is not None
            and self.selection_start != self.selection_end
        )

    @property
    def selection_bounds(self) -> tuple[int, int, int, int] | None:
        if not self.has_selection or not self.selection_start or not self.selection_end:
            return None
        (x0, y0), (x1, y1) = self.selection_start, self.selection_end
        if (y0, x0) > (y1, x1):
            (x0, y0), (x1, y1) = (x1, y1), (x0, y0)
        return x0, y0, x1, y1

    def get_selected_text(self) -> str:
        raise NotImplementedError

    def _after_selection(self) -> None:
        pass

    def clear_selection(self) -> None:
        w: Any = self
        if self._selecting:
            with contextlib.suppress(Exception):
                w.release_mouse()
            self._selecting = False
        if self.selection_start is not None or self.selection_end is not None:
            self.selection_start = None
            self.selection_end = None
            self._after_selection()
            w.refresh()

    def _begin_mouse_select(self, cell: tuple[int, int]) -> None:
        w: Any = self
        with contextlib.suppress(Exception):
            w.capture_mouse()
        self._selecting = True
        self.selection_start = cell
        self.selection_end = cell
        w.refresh()

    def _finish_mouse_select(self, end_cell: tuple[int, int]) -> None:
        w: Any = self
        with contextlib.suppress(Exception):
            w.release_mouse()
        self._selecting = False
        self.selection_end = end_cell
        if self.selection_start != self.selection_end and (text := self.get_selected_text()):
            w.app.copy_to_clipboard(text)
            w.app.notify(f"copied selection ({len(text)} chars)")
        else:
            self.selection_start = None
            self.selection_end = None
        self._after_selection()
        w.refresh()


class _TrackingHistoryScreen(pyte.HistoryScreen):
    """pyte HistoryScreen that counts rows evicted past the scrollback maxlen."""

    def __init__(self, columns: int, lines: int, history: int = 10000) -> None:
        super().__init__(columns, lines, history=history)
        self.evicted = 0

    def index(self) -> None:
        top = self.history.top
        full = bool(top.maxlen and len(top) >= top.maxlen)
        first = top[0] if full else None
        super().index()
        if full and top and top[0] is not first:
            self.evicted += 1


class TerminalPane(Widget, _SelectMixin):
    """An interactive tool running on a real pty, drawn inside the panel.

    objection and the frida REPL are prompt_toolkit programs: they need a tty,
    they move the cursor and they repaint. Piping them into a log turns their
    output into garbage, and suspending the whole TUI to hand them the real
    terminal loses every other panel. A pty plus pyte gives them what they
    expect while the rest of the interface keeps running.
    """

    can_focus = True
    allow_select = False
    # Every key belongs to the child process — ctrl+c has to reach frida — so
    # the one way back out is a key no REPL uses and this pane never forwards.
    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("f8", "leave_terminal", "leave", key_display="f8"),
    ]

    def __init__(self, panel: DevicePanel, pane_id: str | None = None) -> None:
        super().__init__(id=pane_id or f"term-{panel.uid}")
        self.panel = panel
        self.proc: subprocess.Popen | None = None
        self.fd: int | None = None
        self.command: str = "tool"
        self.label: str = "tool"
        self.argv: list[str] = []
        # The spawn is deferred a frame, so `running` is still False in between;
        # without this a second keypress starts a second process and orphans the
        # first, whose pty nobody ever reads or closes.
        self.starting = False
        self._spawn_gen: int = 0
        self._eof_timer: Any = None
        self.exited: int | None = None
        self.vt: pyte.HistoryScreen | None = None
        self.stream: pyte.ByteStream | None = None
        self._styles: dict[tuple, Style] = {}
        self.history_offset: int = 0
        self._write_buf = bytearray()
        self._writing: bool = False
        self._resizing: bool = False

    @property
    def tab_name(self) -> str:
        base = Path(self.command).name or "tool"
        if base == "ssh" or (base == "adb" and "shell" in self.label):
            return "shell"
        return base

    def _live_count(self) -> int:
        return len(self.panel._live_panes()) if hasattr(self.panel, "_live_panes") else 1

    def _close_fd(self) -> None:
        self._write_buf.clear()
        if self.fd is None:
            return
        fd, self.fd = self.fd, None
        self._writing = False
        with contextlib.suppress(RuntimeError, ValueError, OSError):
            loop = asyncio.get_running_loop()
            loop.remove_reader(fd)
            loop.remove_writer(fd)
        with contextlib.suppress(OSError):
            os.close(fd)

    def _write_pty(self, data: bytes) -> None:
        if self.fd is None or not data:
            return
        self._write_buf.extend(data)
        self._flush_pty()

    def _flush_pty(self) -> None:
        if self.fd is None:
            return
        while self._write_buf:
            try:
                wrote = os.write(self.fd, self._write_buf)
            except BlockingIOError:
                if not self._writing:
                    with contextlib.suppress(RuntimeError, ValueError, OSError):
                        asyncio.get_running_loop().add_writer(self.fd, self._flush_pty)
                        self._writing = True
                return
            except OSError:
                self._write_buf.clear()
                break
            del self._write_buf[:wrote]
        if self._writing and self.fd is not None:
            with contextlib.suppress(RuntimeError, ValueError, OSError):
                asyncio.get_running_loop().remove_writer(self.fd)
            self._writing = False

    def _after_selection(self) -> None:
        self._update_border_subtitle()

    @property
    def running(self) -> bool:
        return (
            (self.proc is not None and (self.proc.poll() is None or self.fd is not None))
            or self.exited is not None
            or self._eof_timer is not None
        )

    def start(self, cmd: list[str], label: str = "") -> None:
        """Run cmd in the pane, showing label for it.

        The label is for when the real command line is machinery — the shell's
        PS1 setup, say, which nobody wants to read in a log or a title.
        """
        if self.exited is not None:
            self._teardown()
        if self.running or self.starting:
            self.panel.write("[yellow]a tool is already running in this panel")
            return
        self.starting = True
        self._spawn_gen += 1
        gen = self._spawn_gen
        self.command, self.argv = cmd[0], list(cmd)
        self.label = label or shlex.join(cmd)
        # In the pane's own border: with frida and objection taking a dozen
        # arguments, "which one is this" is the question the pane has to
        # answer without being asked. Spaces around it: a partial border draws
        # the title flush against the rule, where a full box would not.
        self.border_title = f" {escape(self.label)} "
        # The pane has no height until the panel switches to the running layout,
        # and pyte's resize() wipes the screen — so spawn only once the layout
        # has settled, or the program's first output is erased under it.
        self.panel._pane_started(self)
        self.call_after_refresh(self._spawn, cmd, gen)

    def _vt_dims(self, default_cols: int = 20, default_rows: int = 5) -> tuple[int, int]:
        cols = self.content_size.width or self.size.width or default_cols
        rows = self.content_size.height or self.size.height or default_rows
        return max(20, cols), max(5, rows)

    def _spawn(self, cmd: list[str], gen: int = 0) -> None:
        # Stopped in the frame between start() and here — shutdown() does
        # exactly that on an unplug — so there is nothing to spawn any more,
        # and _teardown has already put the layout back.
        if not self.starting or (gen and gen != self._spawn_gen):
            return
        self.starting = False
        # is_attached, not is_mounted: a removed widget answers True to the
        # second one for as long as it exists, so it never caught the panel
        # closing under a spawn. See MOABile.keep_focus_alive.
        if not self.is_attached:               # panel closed before the layout settled
            self.panel._pane_closed(self)
            return
        cols, rows = self._vt_dims(80, 24)
        self.vt = _TrackingHistoryScreen(cols, rows, history=10000)
        self.stream = pyte.ByteStream(self.vt)
        try:
            # Its own controlling terminal: without one, job control and ctrl-c
            # never reach the program. See spawn_on_pty().
            self.proc, master = spawn_on_pty(
                cmd, env={**os.environ, "TERM": "xterm-256color"}, size=(rows, cols))
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            self.vt = self.stream = None
            self.panel._pane_closed(self)
            self.panel.fail(f"{cmd[0]}: {exc}")
            return
        os.set_blocking(master, False)
        self.fd = master
        asyncio.get_running_loop().add_reader(master, self._readable)
        self.panel.write(f"[dim]$ {escape(self.label)}   (f8 leaves the pane)")
        self._update_border_subtitle()
        self.panel._sync_tabs()
        if not self.has_class("-inactive") and getattr(self.panel, "_active_pane", self) is self:
            self.focus()

    def stop(self, *, sync: bool = True) -> None:
        self._teardown(sync=sync)

    def _teardown(self, *, sync: bool = True) -> None:
        self._spawn_gen += 1
        if self._eof_timer is not None:
            self._eof_timer.stop()
            self._eof_timer = None
        was_paused = self.exited is not None
        self.exited = None
        self.history_offset = 0
        self.clear_selection()
        self._close_fd()
        # What the tool printed belongs to the tool's pane, not to the panel
        # log: dumping its last screen there mixed a frida session into the
        # record of what was run against the device. Only the exit is noted.
        proc, self.proc = self.proc, None
        code = proc.poll() if proc else None
        if proc is not None and code is None:
            if not sync and self.is_attached and self.app.is_running:
                safe_killpg(getattr(proc, "pid", None), signal.SIGTERM, own_group=True)
                self.app.run_worker(lambda p=proc: _reap_force(p), thread=True, group="reap")
            else:
                _reap_force(proc)
        self.starting = False
        if self.vt is not None and not was_paused:
            # The one place a tool's exit is reported: both ways out of a tool
            # come through here, and each used to write a line of its own.
            # Only a real exit code is worth naming — one we stopped ourselves
            # comes back as -15 for the SIGTERM, which is noise, not news.
            name = escape(self.command)
            self.panel.write(f"[red]{name} exited with {code}" if code and code > 0
                             else f"[dim]{name} exited[/]")
        self.vt = self.stream = None
        self._styles.clear()
        self.border_subtitle = ""
        _clear_pane_resize(self)
        self.panel._pane_closed(self)

    def _finish_eof(self, gen: int = 0) -> None:
        self._eof_timer = None
        if (gen and gen != self._spawn_gen) or self.vt is None or self.exited is not None:
            return
        code = self.proc.poll() if self.proc else 0
        if code is not None and code > 0 and code not in (130, 143):
            self._pause_on_exit(code)
            return
        self._teardown(sync=False)

    def _readable(self) -> None:
        try:
            data = os.read(self.fd, 65536) if self.fd is not None else b""
        except BlockingIOError:
            return
        except OSError:
            data = b""
        if not data:
            self._close_fd()
            if (
                self.proc is not None
                and self.proc.poll() is None
                and self.is_attached
                and self.app.is_running
            ):
                gen = self._spawn_gen
                self._eof_timer = self.set_timer(
                    0.05, lambda: self._finish_eof(gen), name="pty-eof",
                )
                return
            self._finish_eof(self._spawn_gen)
            return
        assert self.stream
        top_before = self.max_history_offset
        evicted_before = getattr(self.vt, "evicted", 0)
        self.stream.feed(data)
        evicted_delta = getattr(self.vt, "evicted", 0) - evicted_before
        delta = max(0, self.max_history_offset - top_before) + evicted_delta
        if self.history_offset > 0:
            self.history_offset = min(self.max_history_offset, self.history_offset + delta)
            self._update_border_subtitle()
        if (
            evicted_delta > 0
            and self.selection_start is not None
            and self.selection_end is not None
        ):
            sx, sy = self.selection_start
            ex, ey = self.selection_end
            nsy, ney = sy - evicted_delta, ey - evicted_delta
            if nsy < 0 or ney < 0:
                self.clear_selection()
            else:
                self.selection_start = (sx, nsy)
                self.selection_end = (ex, ney)
        self.refresh()

    def _pause_on_exit(self, code: int) -> None:
        """Keep the terminal pane visible when a tool crashes or exits non-zero,
        so errors and tracebacks can be read rather than disappearing in a flash."""
        self._close_fd()
        self.exited = code
        name = escape(self.command)
        self.panel.write(f"[red]{name} exited with {code} — pane kept open to inspect error[/]")
        self._update_border_subtitle()
        self.panel._sync_tabs()
        self.refresh()

    def action_leave_terminal(self) -> None:
        """Hand focus back to the panel; the tool keeps running."""
        self.panel.focus()

    @property
    def max_history_offset(self) -> int:
        if (
            self.vt is not None
            and hasattr(self.vt, "history")
            and hasattr(self.vt.history, "top")
        ):
            return len(self.vt.history.top)
        return 0

    @property
    def current_history_start(self) -> int:
        top = self.max_history_offset
        return max(0, top - min(self.history_offset, top))

    def get_visible_rows(self) -> list[Any]:
        if not self.vt:
            return []
        lines = self.vt.lines
        if self.history_offset == 0 or not self.max_history_offset:
            return [self.vt.buffer[y] for y in range(lines)]
        start = self.current_history_start
        top = self.vt.history.top
        hist = [top[i] for i in range(start, min(start + lines, len(top)))]
        return hist + [self.vt.buffer[y] for y in range(lines - len(hist))]

    def get_selected_text(self) -> str:
        if not (sel := self.selection_bounds) or not self.vt:
            return ""
        x0, y0, x1, y1 = sel
        top = self.vt.history.top if hasattr(self.vt, "history") else ()
        top_len = len(top)
        total = top_len + self.vt.lines
        cols = self.vt.columns
        extracted: list[str] = []

        for y in range(y0, min(y1 + 1, total)):
            row = top[y] if y < top_len else self.vt.buffer[y - top_len]
            xs = x0 if y == y0 else 0
            xe = x1 if y == y1 else cols - 1
            line_str = "".join(
                row[x].data for x in range(xs, min(xe + 1, cols))
            ).rstrip()
            extracted.append(line_str)

        return "\n".join(extracted).strip("\n")

    def scroll_up(self, count: int = 3, **kwargs: Any) -> None:  # type: ignore[override]
        if not self.vt:
            return
        self.history_offset = min(self.max_history_offset, self.history_offset + count)
        self._update_border_subtitle()
        self.refresh()

    def scroll_down(self, count: int = 3, **kwargs: Any) -> None:  # type: ignore[override]
        if not self.vt:
            return
        self.history_offset = max(0, self.history_offset - count)
        self._update_border_subtitle()
        self.refresh()

    def _update_border_subtitle(self) -> None:
        hint = "f6/f7: switch · f8: leave pane" if self._live_count() > 1 else "f8: leave pane"
        if self.exited is not None:
            self.border_subtitle = (
                f" [bold red]exited with code {self.exited} · enter / esc close[/] "
            )
        elif self.has_selection and not self._selecting:
            self.border_subtitle = " [bold green]copied selection[/] · [dim]esc clear[/] "
        elif self.history_offset > 0:
            max_offset = self.max_history_offset
            self.border_subtitle = (
                f" [bold yellow]▲ scroll -{self.history_offset}/{max_offset}[/] · "
                f"[dim]{hint}[/] "
            )
        elif self.running:
            self.border_subtitle = f" [dim]{hint}[/] "
        else:
            self.border_subtitle = ""

    def _mouse_cell(self, event: events.MouseEvent) -> tuple[int, int]:
        assert self.vt
        adj_x = event.x - self.content_offset.x
        adj_y = event.y - self.content_offset.y
        x = max(0, min(adj_x, self.vt.columns - 1))
        y = self.current_history_start + max(0, min(adj_y, self.vt.lines - 1))
        return x, y

    def on_mouse_scroll_up(self, event: events.MouseScrollUp) -> None:
        if self.running:
            event.stop()
            event.prevent_default()
            self.scroll_up(3)
            if self._selecting and self.vt:
                self.selection_end = self._mouse_cell(event)
                self.refresh()

    def on_mouse_scroll_down(self, event: events.MouseScrollDown) -> None:
        if self.running:
            event.stop()
            event.prevent_default()
            self.scroll_down(3)
            if self._selecting and self.vt:
                self.selection_end = self._mouse_cell(event)
                self.refresh()

    def on_leave(self) -> None:
        if not self._resizing:
            self.set_class(False, "-hover-divider")

    def on_mouse_down(self, event: events.MouseDown) -> None:
        if not self.running or not self.vt or event.button != 1:
            return
        if _begin_pane_resize(self, event):
            return
        adj_y = event.y - self.content_offset.y
        if adj_y < 0 or adj_y >= self.vt.lines:
            return
        self.focus()
        self._begin_mouse_select(self._mouse_cell(event))

    def on_mouse_move(self, event: events.MouseMove) -> None:
        if _move_pane_resize(self, event):
            return
        if not self._selecting or not self.vt:
            self.set_class(_pane_on_divider(self, event), "-hover-divider")
            return
        rows = self.vt.lines
        adj_y = event.y - self.content_offset.y
        if adj_y < 0:
            self.scroll_up(max(1, -adj_y))
        elif adj_y >= rows:
            self.scroll_down(max(1, adj_y - rows + 1))
        self.selection_end = self._mouse_cell(event)
        self.refresh()

    def on_mouse_up(self, event: events.MouseUp) -> None:
        if _end_pane_resize(self, event):
            return
        if not self._selecting or not self.vt:
            return
        self._finish_mouse_select(self._mouse_cell(event))

    def on_paste(self, event: events.Paste) -> None:
        if not self.running or self.fd is None:
            return
        event.stop()
        event.prevent_default()
        had_scroll = self.history_offset > 0
        self.history_offset = 0
        self.clear_selection()
        if had_scroll:
            self._update_border_subtitle()
            self.refresh()
        if event.text:
            self._write_pty(event.text.encode("utf-8"))

    def on_key(self, event: events.Key) -> None:
        if event.key in ("f6", "f7") and self._live_count() > 1:
            self.panel.cycle_pane(-1 if event.key == "f6" else 1)
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() in ("shift+pageup", "shift+page_up"):
            self.scroll_up(max(1, self.size.height // 2))
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() in ("shift+pagedown", "shift+page_down"):
            self.scroll_down(max(1, self.size.height // 2))
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() == "shift+home":
            self.history_offset = self.max_history_offset
            self._update_border_subtitle()
            self.refresh()
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() == "shift+end":
            self.history_offset = 0
            self._update_border_subtitle()
            self.refresh()
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() in ("ctrl+shift+c", "shift+ctrl+c"):
            text = self.get_selected_text() or self.render().plain.strip()
            if text:
                self.app.copy_to_clipboard(text)
                self.app.notify(f"copied ({len(text)} chars)")
                self.clear_selection()
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() == "ctrl+c" and self.has_selection:
            text = self.get_selected_text()
            if text:
                self.app.copy_to_clipboard(text)
                self.app.notify(f"copied selection ({len(text)} chars)")
            self.clear_selection()
            event.stop()
            event.prevent_default()
            return
        if event.key.lower() == "escape" and self.has_selection:
            self.clear_selection()
            event.stop()
            event.prevent_default()
            return
        if self.exited is not None:
            if event.key.lower() in ("escape", "enter", "space", "q", "f8", "ctrl+c"):
                self._teardown(sync=False)
            event.stop()
            event.prevent_default()
            return
        # f8 first: this handler stops every key before bindings are looked at,
        # so the way out of the pane has to be let through here or it is eaten
        # along with the rest.
        if event.key == "f8" or not self.running or self.fd is None:
            return
        if self.history_offset > 0:
            self.history_offset = 0
            self._update_border_subtitle()
            self.refresh()
        if self.has_selection:
            self.clear_selection()
        event.stop()
        event.prevent_default()
        data = KEYS.get(event.key)
        # a-z only: Textual names "ctrl+1" and "ctrl+@" the same shape, and the
        # arithmetic below goes negative there — bytes() raises, inside a key
        # handler, which takes the whole app down.
        if data is None and (m := re.fullmatch(r"ctrl\+([a-zA-Z])", event.key)):
            data = bytes([ord(m.group(1).lower()) - 96])
        if data is None and event.character:
            data = event.character.encode()
        if data:
            self._write_pty(data)

    def _resize_vt(self, rows: int, cols: int) -> None:
        """Resize pyte screen while preserving scrollback and visible lines."""
        assert self.vt
        vt = self.vt
        old_rows, old_cols = vt.lines, vt.columns
        if rows < old_rows:
            cy = min(vt.cursor.y, old_rows - 1)
            drop = max(0, cy - rows + 1)
            for y in range(drop):
                vt.history.top.append(vt.buffer[y])
            if drop:
                for y in range(rows):
                    vt.buffer[y] = vt.buffer[y + drop]
            for y in range(rows, old_rows):
                vt.buffer.pop(y, None)
            vt.cursor.y = max(0, cy - drop)
        elif rows > old_rows:
            pull = min(rows - old_rows, len(vt.history.top))
            if pull:
                restored = [vt.history.top.pop() for _ in range(pull)][::-1]
                for y in range(old_rows - 1, -1, -1):
                    vt.buffer[y + pull] = vt.buffer[y]
                for y, row in enumerate(restored):
                    for k in [x for x in row if x >= cols]:
                        row.pop(k, None)
                    vt.buffer[y] = row
                vt.cursor.y = min(rows - 1, vt.cursor.y + pull)
        if cols < old_cols:
            for line in vt.buffer.values():
                for x in [k for k in line if k >= cols]:
                    line.pop(x, None)
        if cols != old_cols:
            vt.tabstops = set(range(8, cols, 8))
        vt.cursor.x = min(vt.cursor.x, cols - 1)
        vt.lines, vt.columns = rows, cols
        vt.set_margins()
        vt.dirty.update(range(rows))

    def on_resize(self) -> None:
        if (
            self.running
            and self.vt
            and not self.has_class("-inactive")
            and (self.content_size.width or self.size.width)
            and (self.content_size.height or self.size.height)
        ):
            cols, rows = self._vt_dims()
            if (rows, cols) == (self.vt.lines, self.vt.columns):
                return
            self.history_offset = 0
            self.clear_selection()
            self._resize_vt(rows, cols)
            if self.fd is not None:
                _set_winsize(self.fd, rows, cols)
                safe_killpg(getattr(self.proc, "pid", None), signal.SIGWINCH)
            self._update_border_subtitle()
            self.refresh()

    def render(self) -> Text:
        if not self.vt:
            return Text("")
        cursor = self.vt.cursor
        show_cursor = self.history_offset == 0 and not cursor.hidden
        out = Text()
        rows = self.get_visible_rows()
        sel = self.selection_bounds
        cols = self.vt.columns
        num_rows = len(rows)
        start = self.current_history_start
        for y, row in enumerate(rows):
            # Runs of identical style, so a full repaint is a few dozen spans
            # instead of one per character cell.
            abs_row = start + y
            sel_lo, sel_hi = cols, -1
            if sel is not None:
                x0, y0, x1, y1 = sel
                if y0 == y1 == abs_row:
                    sel_lo, sel_hi = x0, x1
                elif y0 < abs_row < y1:
                    sel_lo, sel_hi = 0, cols - 1
                elif abs_row == y0 and y0 != y1:
                    sel_lo, sel_hi = x0, cols - 1
                elif abs_row == y1 and y0 != y1:
                    sel_lo, sel_hi = 0, x1
            run, style = "", None
            for x in range(cols):
                char = row[x]
                is_cursor = show_cursor and y == cursor.y and x == cursor.x
                is_rev = bool(is_cursor ^ char.reverse ^ (sel_lo <= x <= sel_hi))
                key = (
                    char.fg,
                    char.bg,
                    char.bold,
                    char.italics,
                    char.underscore,
                    is_rev,
                )
                # Building a Style per cell per repaint dominated the cost of
                # drawing the pane; there are only a handful of distinct ones.
                if (here := self._styles.get(key)) is None:
                    if len(self._styles) >= 4096:
                        self._styles.clear()
                    here = self._styles[key] = Style(
                        color=pyte_color(char.fg),
                        bgcolor=pyte_color(char.bg),
                        bold=char.bold,
                        italic=char.italics,
                        underline=char.underscore,
                        reverse=is_rev,
                    )
                if here is not style:
                    out.append(run, style)
                    run, style = "", here
                run += char.data
            out.append(run, style)
            if y != num_rows - 1:
                out.append("\n")
        return out



def _set_winsize(fd: int, rows: int, cols: int) -> None:
    with contextlib.suppress(OSError):
        fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))


def _kill_and_wait(proc: subprocess.Popen, sig: int) -> None:
    safe_killpg(getattr(proc, "pid", None), sig, own_group=True)
    with contextlib.suppress(
        subprocess.TimeoutExpired, ProcessLookupError, OSError, AttributeError
    ):
        proc.wait(timeout=2)


def reap(proc: subprocess.Popen | None) -> None:
    """Send SIGTERM to a long-lived process group and wait briefly for exit.

    The whole group, because half of these spawn a child that holds the work
    — scrcpy runs adb, and killing the parent alone leaves it — and every one
    of them is started in a session of its own, so the group is exactly that
    child and its own children. Waited for either way: a terminated child
    nobody waits on stays a zombie for as long as the app runs.

    Used as the initial graceful termination step by _reap_force(), which
    escalates to SIGKILL if the process group ignores SIGTERM.
    """
    if not proc or proc.poll() is not None:
        return
    _kill_and_wait(proc, signal.SIGTERM)


def _reap_force(proc: subprocess.Popen) -> None:
    """Terminate a process group, escalating to SIGKILL if it ignores SIGTERM."""
    reap(proc)
    if proc.poll() is None:
        _kill_and_wait(proc, signal.SIGKILL)


def _drain_pipe_lines(pipe: IO[bytes] | None, buf: deque[str]) -> None:
    """Drain stderr lines from a child process into buf until EOF."""
    if pipe is None:
        return
    try:
        for raw in pipe:
            if line := raw.decode(errors="replace").strip():
                buf.append(line)
    except OSError:
        pass
    finally:
        with contextlib.suppress(OSError):
            pipe.close()


def spawn_on_pty(argv: list[str], env: dict[str, str] | None = None,
                 size: tuple[int, int] | None = None) -> tuple[subprocess.Popen, int]:
    """Start a program on a pty of its own and hand back the near end.

    The child gets that pty as its *controlling* terminal, not merely as its
    stdin, and that distinction is the whole point of this function. ssh reads
    a password from /dev/tty and from nowhere else, and frida's REPL wants job
    control — and neither exists for a process that only has a terminal on fd
    0. `setsid` alone does not claim one: the ioctl does, and preexec_fn is
    the only place it can be made from. (A shell would paper over it by
    reopening the terminal itself, which is why this is easy to miss.)

    Returns (process, the pty's near end). Closing that end hangs up everyone
    attached to it, so hold it for as long as the child has to live.
    """
    primary, secondary = pty.openpty()
    if size:
        _set_winsize(primary, *size)

    def child() -> None:
        # Two syscalls, no allocation, and the second one is the one that
        # matters. See the docstring.
        os.setsid()
        fcntl.ioctl(0, termios.TIOCSCTTY, 0)

    try:
        proc = subprocess.Popen(
            argv, stdin=secondary, stdout=secondary, stderr=secondary,
            preexec_fn=child,  # noqa: PLW1509 — see child()
            env=env, close_fds=True)
    except BaseException:
        os.close(primary)
        os.close(secondary)
        raise
    os.close(secondary)
    return proc, primary


class ValueItem(ListItem):
    """List row carrying its value; serials and package names are not valid ids."""

    def __init__(self, value: str, label: Text) -> None:
        # Text, not markup: serials and package names are not ours to trust.
        super().__init__(Label(label))
        self.value = value
        if value.endswith("/"):
            self.add_class("-dir")


class NavListView(ListView):
    """ListView whose pageup/pagedown/home/end move the cursor, not just scroll."""

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("pageup", "cursor_page_up", "page up", show=False),
        Binding("pagedown", "cursor_page_down", "page down", show=False),
        Binding("home", "cursor_home", "first", show=False),
        Binding("end", "cursor_end", "last", show=False),
    ]

    def _move_cursor(self, target: int) -> None:
        if count := len(self._nodes):
            self.index = max(0, min(count - 1, target))

    def _page_step(self) -> int:
        height = self.scrollable_content_region.height or self.size.height
        cur = self.highlighted_child
        item_h = cur.region.height if cur is not None and cur.region.height > 0 else 1
        return max(1, height // item_h - 1) if height > item_h else 1

    def action_cursor_page_down(self) -> None:
        self._move_cursor((self.index or 0) + self._page_step())

    def action_cursor_page_up(self) -> None:
        self._move_cursor((self.index or 0) - self._page_step())

    def action_cursor_home(self) -> None:
        self._move_cursor(0)

    def action_cursor_end(self) -> None:
        self._move_cursor(len(self._nodes) - 1)


async def _replace_list_items(lv: ListView, items: list[ValueItem]) -> None:
    """Await clearing stale rows and mounting replacements without late index reset."""
    if inspect.isawaitable(cleared := lv.clear()):
        await cleared
    if items and lv.is_attached:
        items[0].highlighted = True
        mounted = lv.extend(items)
        lv.index = 0
        if inspect.isawaitable(mounted):
            await mounted


class BarKey(Static):
    """A key pinned to one end of the bottom row.

    b and h open and close a panel instead of doing something to a device, and
    both are worth more where they cannot scroll away: seventeen keys share the
    bar between them and a narrow terminal shows only the front of it, which is
    exactly when h — the key that lists the ones cut off — has to still be
    there. Each sits on the side of what it opens: b at the left edge over the
    sidebar, h at the right.
    """

    def __init__(self, key: str, label: str, tooltip: str, id: str | None = None) -> None:
        # The footer's own colours, so a pinned key reads as part of the bar
        # rather than as a widget that happens to sit beside it.
        super().__init__(f"[$footer-key-foreground on $footer-key-background]{key}[/]"
                         f" [$footer-description-foreground]{label}[/]", id=id)
        self.key = key
        self.tooltip = tooltip

    def on_click(self) -> None:
        """Clickable, the way every key in the bar beside it is."""
        self.app.simulate_key(self.key)


class ToolTab(Static):
    """One clickable tab in a device panel's tool tab bar."""

    def __init__(
        self,
        panel: DevicePanel,
        pane: TerminalPane | StreamPane,
        index: int,
        active: bool,
    ) -> None:
        super().__init__("")
        self.panel = panel
        self.pane = pane
        self.sync(index, active)

    def sync(self, index: int, active: bool) -> None:
        mark = " !" if self.pane.exited else (" ·" if self.pane.exited == 0 else "")
        self.update(f"{index}:{escape(self.pane.tab_name)}{mark} ×")
        self.set_class(active, "-active")
        self.set_class(bool(self.pane.exited), "-exited")

    def on_mouse_down(self, event: events.MouseDown) -> None:
        event.stop()
        event.prevent_default()
        if event.button == 2 or (
            event.button == 1 and self.size.width >= 3 and event.x >= self.size.width - 2
        ):
            self.pane.stop(sync=False)
        elif event.button == 1:
            self.panel.select_pane(self.pane)


def format_log_lines(lines: Iterable[str], keyword: str = "") -> Text:
    """Render log lines as plain Text, highlighting case-insensitive keyword matches."""
    text = Text()
    pat = re.compile(re.escape(keyword), re.IGNORECASE) if keyword else None
    for i, line in enumerate(lines):
        if i > 0:
            text.append("\n")
        if pat is None:
            text.append(line)
            continue
        pos = 0
        for m in pat.finditer(line):
            if m.start() > pos:
                text.append(line[pos:m.start()])
            text.append(line[m.start():m.end()], style="bold black on yellow")
            pos = m.end()
        text.append(line[pos:])
    return text


def push_history(history: list[str] | None, value: str) -> None:
    """Append a non-empty entry to an in-memory history list, deduplicated."""
    if history is not None and (clean := value.strip()):
        with contextlib.suppress(ValueError):
            history.remove(clean)
        history.append(clean)


def step_input_history(
    field: Input,
    history: list[str] | None,
    idx: int,
    draft: str | None,
    delta: int,
) -> tuple[int, str | None]:
    """Cycle an Input widget through session command history, keeping typed drafts."""
    if not history:
        return idx, draft
    if delta < 0:
        if idx == len(history) or (idx == len(history) - 1 and field.value != history[-1]):
            draft = field.value
            idx = len(history)
        if idx > 0:
            idx -= 1
            field.value = history[idx]
            field.action_end()
        return idx, draft
    limit = len(history) if draft is not None else len(history) - 1
    if idx < limit:
        idx += 1
        field.value = (draft or "") if idx == len(history) else history[idx]
        field.action_end()
    return idx, draft


class LogoScreen(ModalScreen[None]):
    """The name, once, on the way in. It leaves by itself; any key hurries it.

    A screen of its own because it cannot share one: even halved, the drawing
    is taller than the list of tools it would otherwise sit above. Shown only
    where there is room for it — a terminal too small gets the tool check
    straight away rather than a logo with its head cut off.
    """

    # The column is only as wide as the drawing, so centring the column
    # centres the drawing — and the name centres inside that same width
    # rather than inside its own handful of characters.
    CSS = ("LogoScreen { align: center middle; background: $surface; }\n"
           "LogoScreen Vertical { width: auto; height: auto; }\n"
           "LogoScreen .art { width: auto; color: $accent; }\n")

    def compose(self) -> ComposeResult:
        with Vertical():
            yield Static(LOGO, classes="art", markup=False)

    def on_mount(self) -> None:
        # Long enough to read, short enough that nobody has to dismiss it: this
        # is the screen in front of every single launch, and a keypress to get
        # past a logo is a toll.
        self.set_timer(LOGO_SECONDS, self.leave)

    def leave(self) -> None:
        # Only from the top of the stack: the timer can still fire after a key
        # has already taken it off.
        if self.is_active:
            self.dismiss(None)

    def on_key(self, event: events.Key) -> None:
        """Any key at all: this is a splash, not a question."""
        event.stop()
        self.leave()

    def on_mouse_down(self, event: events.MouseDown) -> None:
        event.stop()
        self.leave()


class DepsScreen(ModalScreen[str]):
    """Startup gate: the core tools, plus everything one device family needs.

    A machine with no libimobiledevice can still drive Android, and one with no
    adb can still drive an iPhone, so what blocks the way in is a missing core
    tool or neither family being complete — not every row having a tick.
    """

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("enter,space", "go", "continue"),
        Binding("r", "recheck", "recheck"),
        Binding("q,escape", "quit", "quit"),
    ]
    CSS = (modal_css("DepsScreen", 86, 40) + "DepsScreen .how { padding-left: 20; }\n"
           "DepsScreen #box { overflow-y: auto; }")

    def __init__(self, tools: list[Tool]) -> None:
        super().__init__()
        self.tools = tools
        self.missing = [t for t in tools if not t.present]
        self.ready = [f for f in FAMILIES if all(t.present for t in tools if t.family == f)]
        # A core tool missing, or no family complete: either way there is
        # nothing this app could usefully do past this screen.
        self.blocked = any(not t.family for t in self.missing) or not self.ready

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield Static("[b]MOABile[/]  [dim]mother of all mobile[/]"
                         "  ·  [b]tool check[/]\n")
            for tool in self.tools:
                mark = "[$success]✓[/]" if tool.present else "[$error]✗[/]"
                shown = tool.version if tool.present else "missing"
                # Padded on the visible text, not the markup: the tags in
                # "[$error]missing[/]" are not columns on the screen.
                state = escape(shown) if tool.present else "[$error]missing[/]"
                pad = " " * max(1, 13 - len(shown))
                family = f"[dim]{tool.family}[/] " if tool.family else ""
                yield Static(f"{mark} [b]{tool.name:<17}[/] {state}{pad}{family}"
                             f"[dim]{tool.why}[/]")
                if not tool.present and tool.source:
                    # The class carries the indent, so a hint that wraps stays
                    # in its column instead of starting again at the border.
                    yield Static(f"[dim]from {tool.source}[/]", classes="how")
            if self.blocked:
                needed = [t.name for t in self.missing if not (self.ready and t.family)]
                names = ", ".join(needed)
                yield Static(f"\n[$error]install {names} first.[/]  [dim]r recheck · q quit[/]")
            else:
                # Which families this leaves usable, because the missing rows
                # above stay red and would otherwise read as a broken app.
                short = [t.name for t in self.missing]
                gone = f"  [dim](no {', '.join(short)}: " + \
                       f"{', '.join(f for f in FAMILIES if f not in self.ready)} is out)[/]" \
                       if short else ""
                yield Static(f"\n[dim]enter continue · r recheck · q quit[/]"
                             f"  [$success]{' and '.join(self.ready)}[/]{gone}")

    def action_go(self) -> None:
        # No way past this screen while nothing here can drive a device: half
        # the bindings would fail later with an error that says nothing useful.
        self.dismiss("recheck" if self.blocked else "go")

    def action_recheck(self) -> None:
        self.dismiss("recheck")

    def action_quit(self) -> None:
        self.dismiss("quit")


class AskScreen(ModalScreen[str | None]):
    """One line of text, prefilled with whatever it was before."""

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("escape", "cancel", "cancel"),
        Binding("up", "history_prev", "previous", show=False),
        Binding("down", "history_next", "next", show=False),
    ]
    CSS = modal_css("AskScreen", 92)
    HINT = "[dim]enter accept · esc cancel[/]"

    def __init__(
        self,
        title: str,
        value: str,
        hint: str = "",
        secret: bool = False,
        history: list[str] | None = None,
    ) -> None:
        super().__init__()
        self.title_text, self.value, self.hint = title, value, hint
        # A password is the one thing asked for here that must not be on
        # screen: panels are shared, and screenshots are one key away.
        self.secret = secret
        self.history = history
        self._history_idx = len(history) if history is not None else 0
        self._draft: str | None = None
        if self.history and self.value.strip() and self.value.strip() == self.history[-1]:
            self._history_idx = len(self.history) - 1

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield Static(f"[b]{escape(self.title_text)}[/]")
            if self.hint:
                yield Static(f"[dim]{escape(self.hint)}[/]")
            yield Input(value=self.value, id="answer", password=self.secret)
            hint_text = self.HINT
            if self.history is not None:
                hint_text = hint_text.replace("enter accept", "enter accept · ↑/↓ history")
                hint_text = hint_text.replace("enter run", "enter run · ↑/↓ history")
            yield Static(hint_text)

    def on_mount(self) -> None:
        # NoMatches: a modal can be pushed and taken off again before its own
        # children are mounted, and an exception here takes the whole app down.
        with contextlib.suppress(NoMatches):
            self.query_one("#answer", Input).focus()

    def _step_history(self, delta: int) -> None:
        if not self.history:
            return
        with contextlib.suppress(NoMatches):
            self._history_idx, self._draft = step_input_history(
                self.query_one("#answer", Input), self.history,
                self._history_idx, self._draft, delta,
            )

    def action_history_prev(self) -> None:
        """Recall previous entry in history (up arrow)."""
        self._step_history(-1)

    def action_history_next(self) -> None:
        """Recall next entry in history (down arrow)."""
        self._step_history(1)

    def add(self, token: str, *, replace: bool = False) -> None:
        """Set or append an argument in #answer, leaving the cursor at the end."""
        with contextlib.suppress(NoMatches):
            answer = self.query_one("#answer", Input)
            answer.value = token if replace else f"{answer.value.strip()} {token}".strip()
            answer.action_end()
            answer.focus()

    @on(Input.Submitted)
    def submitted(self, event: Input.Submitted) -> None:
        val = event.value
        if not self.secret:
            push_history(self.history, val)
        self.dismiss(val)

    def action_cancel(self) -> None:
        self.dismiss(None)


def _read_presets() -> tuple[dict[str, dict[str, str]], str | None]:
    """Read saved argument presets from PRESETS, or ({}, err) on read/JSON failure."""
    if not PRESETS.exists():
        return {}, None
    try:
        raw = json.loads(PRESETS.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {}, str(exc)
    if not isinstance(raw, dict):
        return {}, "presets file must be a JSON object"
    out: dict[str, dict[str, str]] = {}
    for kind, group in raw.items():
        if not isinstance(kind, str) or not isinstance(group, dict):
            continue
        entries = {
            name.strip(): args
            for name, args in group.items()
            if isinstance(name, str) and isinstance(args, str)
            and name.strip() and args.strip()
        }
        if entries:
            out[kind] = entries
    return out, None


def _write_presets(data: dict[str, dict[str, str]]) -> str | None:
    """Atomically write presets, removing the file and empty dir when none remain."""
    clean = {kind: entries for kind, entries in data.items() if entries}
    if not clean:
        try:
            PRESETS.unlink(missing_ok=True)
        except OSError as exc:
            return str(exc)
        with contextlib.suppress(OSError):
            PRESETS.parent.rmdir()
        return None
    tmp: Path | None = None
    try:
        PRESETS.parent.mkdir(parents=True, exist_ok=True)
        fd, name = tempfile.mkstemp(prefix=".presets-", suffix=".tmp", dir=PRESETS.parent)
        tmp = Path(name)
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(clean, handle, indent=2, sort_keys=True)
            handle.write("\n")
        os.replace(tmp, PRESETS)
    except OSError as exc:
        if tmp is not None:
            with contextlib.suppress(OSError):
                tmp.unlink(missing_ok=True)
        return str(exc)
    return None


def save_preset(kind: str, name: str, args: str) -> str | None:
    """Save or overwrite a named preset under `kind`."""
    data, err = _read_presets()
    if err is not None:
        return err
    data.setdefault(kind, {})[name] = args
    return _write_presets(data)


def delete_preset(kind: str, name: str) -> str | None:
    """Delete a named preset under `kind`, returning an error string on failure."""
    data, err = _read_presets()
    if err is not None:
        return err
    group = data.get(kind)
    if not group or name not in group:
        return None
    del group[name]
    return _write_presets(data)


class PresetsScreen(ModalScreen[tuple[str, str] | None]):
    """Pick, append, or delete saved argument presets for Frida or Objection."""

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("escape,q", "close", "cancel"),
        Binding("a", "append", "append"),
        Binding("d", "delete", "delete"),
    ]
    CSS = modal_css("PresetsScreen", 104, 28) + """
    PresetsScreen ListView { height: 1fr; max-height: 100%; }
    """

    def __init__(self, kind: str) -> None:
        super().__init__()
        self.kind = kind
        self.entries: dict[str, str] = {}

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield Static(id="where")
            yield NavListView(id="presets")
            yield Static("[dim]enter load · a append · d delete · esc close[/]")

    async def on_mount(self) -> None:
        await self.refresh_list()
        if self.is_attached:
            with contextlib.suppress(NoMatches):
                self.query_one("#presets", ListView).focus()

    async def refresh_list(self) -> None:
        data, err = _read_presets()
        self.entries = dict(
            sorted(data.get(self.kind, {}).items(), key=lambda kv: kv[0].casefold())
        )
        status = f"  [$error]{escape(err)}[/]" if err else f"  ·  {len(self.entries)}"
        with contextlib.suppress(NoMatches):
            self.query_one("#where", Static).update(
                f"[b]{escape(self.kind)} presets[/]{status}"
                f"  [dim]{escape(str(PRESETS))}[/]"
            )
            lv = self.query_one("#presets", ListView)
            if not self.entries:
                items = [ValueItem(
                    "", Text("no presets saved yet — ctrl+s in the prompt saves one", "dim")
                )]
            else:
                items = []
                for name, args in self.entries.items():
                    raw = args.replace("\n", " ")
                    preview = raw[:119] + "…" if len(raw) > 120 else raw
                    items.append(ValueItem(
                        name, Text.assemble((name, "bold"), (f"\n  {preview}", "dim"))
                    ))
            await _replace_list_items(lv, items)

    def _selected_name(self) -> str:
        item = self.query_one("#presets", ListView).highlighted_child
        return item.value if isinstance(item, ValueItem) else ""

    @on(ListView.Selected, "#presets")
    def picked(self, event: ListView.Selected) -> None:
        if isinstance(item := event.item, ValueItem) and item.value in self.entries:
            self.dismiss(("replace", self.entries[item.value]))

    def action_append(self) -> None:
        if (name := self._selected_name()) in self.entries:
            self.dismiss(("append", self.entries[name]))

    @work
    async def action_delete(self) -> None:
        if (name := self._selected_name()) not in self.entries:
            return
        if not await self.app.push_screen_wait(
            ConfirmScreen(f"delete {self.kind} preset '{name}'", "delete", "cancel")
        ):
            return
        if err := delete_preset(self.kind, name):
            self.notify(f"could not delete preset: {err}", severity="error")
            return
        self.notify(f"deleted {self.kind} preset '{name}'")
        await self.refresh_list()

    def action_close(self) -> None:
        self.dismiss(None)


class ArgsScreen(AskScreen):
    """Argument prompt with script browsing and named opt-in presets."""

    PRESET_KIND: ClassVar[str] = ""
    SCRIPT_FLAG: ClassVar[str] = ""
    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("ctrl+o", "pick_local", "open script"),
        Binding("ctrl+p", "pick_preset", "presets"),
        Binding("ctrl+s", "save_preset", "save preset"),
    ]

    def __init__(
        self,
        title: str,
        value: str,
        hint: str = "",
        local_dir: str = ".",
        history: list[str] | None = None,
    ) -> None:
        super().__init__(title, value, hint, history=history)  # never secret: these are arguments
        # Where the script browser opens, and where it was left: the caller
        # reads it back off the screen to remember it for next time.
        self.local_dir = local_dir

    @work
    async def action_pick_local(self) -> None:
        if path := await self.app.push_screen_wait(ScriptScreen(self.local_dir)):
            self.local_dir = str(Path(path).parent)
            self.add(f"{self.SCRIPT_FLAG} {shlex.quote(path)}")

    @work
    async def action_pick_preset(self) -> None:
        if picked := await self.app.push_screen_wait(PresetsScreen(self.PRESET_KIND)):
            mode, value = picked
            self.add(value, replace=(mode != "append"))

    @work
    async def action_save_preset(self) -> None:
        current = ""
        with contextlib.suppress(NoMatches):
            current = self.query_one("#answer", Input).value.strip()
        if not current:
            self.notify("enter arguments before saving a preset", severity="warning")
            return
        name = await self.app.push_screen_wait(AskScreen(
            f"save {self.PRESET_KIND} preset", "",
            f"name for this group — saved to {PRESETS}",
        ))
        if not name or not (name := name.strip()):
            return
        data, err = _read_presets()
        if err is not None:
            self.notify(f"could not read presets: {err}", severity="error")
            return
        if name in data.get(self.PRESET_KIND, {}) and not await self.app.push_screen_wait(
            ConfirmScreen(f"overwrite {self.PRESET_KIND} preset '{name}'", "overwrite", "cancel")
        ):
            return
        if err := save_preset(self.PRESET_KIND, name, current):
            self.notify(f"could not save preset: {err}", severity="error")
            return
        self.notify(f"saved {self.PRESET_KIND} preset '{name}'")


class FridaArgsScreen(ArgsScreen):
    """The frida argument line, with script, codeshare, and preset pickers."""

    PRESET_KIND = "frida"
    SCRIPT_FLAG = "-l"
    CSS = modal_css("FridaArgsScreen", 92)
    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("ctrl+g", "pick_codeshare", "get from codeshare"),
    ]
    HINT = (
        "[dim]enter run · ctrl+o script · ctrl+g codeshare"
        " · ctrl+p presets · ctrl+s save · esc cancel[/]"
    )

    @work
    async def action_pick_codeshare(self) -> None:
        if slug := await self.app.push_screen_wait(CodeshareScreen()):
            self.add(f"--codeshare {shlex.quote(slug)}")


class ObjectionArgsScreen(ArgsScreen):
    """The objection argument line, for startup commands, scripts, and presets."""

    PRESET_KIND = "objection"
    SCRIPT_FLAG = "--startup-script"
    CSS = modal_css("ObjectionArgsScreen", 92)
    HINT = (
        "[dim]enter run · ctrl+o script · ctrl+p presets"
        " · ctrl+s save · esc cancel · empty for default[/]"
    )


class ConfirmScreen(ModalScreen[Any]):
    """A yes/no question. Enter and escape both take the answer that changes
    nothing, so leaning on the keyboard never overwrites anything."""

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("y", "yes", "yes"),
        Binding("n,escape,enter", "no", "no"),
    ]
    CSS = modal_css("ConfirmScreen", 92)

    def __init__(self, question: str, yes: str, no: str,
                 extra: tuple[str, str] | None = None) -> None:
        super().__init__()
        self.question, self.yes, self.no = question, yes, no
        self.extra = extra

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield Static(f"[b]{escape(self.question)}[/]\n")
            yield Static(f"[b]y[/]  {escape(self.yes)}")
            yield Static(f"[b]n[/]  {escape(self.no)}   [dim](enter, esc)[/]")
            if self.extra:
                k, desc = self.extra
                yield Static(f"[b]{escape(k)}[/]  {escape(desc)}")

    def action_yes(self) -> None:
        self.dismiss(True)

    def action_no(self) -> None:
        self.dismiss(False)

    def on_key(self, event: events.Key) -> None:
        if self.extra and event.key == self.extra[0]:
            self.dismiss(self.extra[0])
            event.prevent_default()
            event.stop()


class FileList(Vertical):
    """One filesystem in one column: what it is, where we are, what is here.

    Two of these side by side are the file browser — the host adb runs on and
    the device — and only the listing differs, so that is all a subclass gives.
    """

    DEFAULT_CSS = """
    FileList { width: 1fr; padding: 0 1; }
    FileList > Input { border: none; background: $panel; }
    FileList > ListView { height: 1fr; max-height: 100%; background: transparent; }
    """

    class Chose(Message):
        """Enter on a file, not a directory."""

        def __init__(self, side: FileList, path: str) -> None:
            super().__init__()
            self.side, self.path = side, path

    class Moved(Message):
        """The column is showing a different directory."""

    def __init__(self, path: str) -> None:
        super().__init__()
        self.path = path

    def compose(self) -> ComposeResult:
        yield Static(self.title())
        yield Input(value=self.path, placeholder="type a path, enter to go")
        yield NavListView()

    def on_mount(self) -> None:
        self.reload()

    def title(self) -> str:
        raise NotImplementedError

    async def listing(self) -> tuple[int, str]:
        """(exit code, one name per line, directories suffixed with "/")."""
        raise NotImplementedError

    async def delete(self, path: str) -> tuple[int, str]:
        """Delete one file. (exit code, what to report).

        Files only, on both sides: a directory here would take whatever is
        inside it with no way to look first — see FilesScreen.file_at_cursor,
        which is what stops the key, and the `rm` and `unlink` below, which
        refuse one even if it ever got past.

        Not `remove`: a FileList is a Widget, and Widget.remove() already
        means "take this off the screen" — one Textual call away from
        deleting the wrong thing entirely.
        """
        raise NotImplementedError

    async def rename(self, path: str, name: str) -> tuple[int, str]:
        """Rename within the same directory. (exit code, what to report)."""
        raise NotImplementedError

    async def exists(self, name: str) -> bool:
        """Whether a child name exists in this directory."""
        raise NotImplementedError

    def child(self, name: str) -> str:
        return f"{self.path.rstrip('/')}/{name.rstrip('/')}"

    def go(self, path: str) -> None:
        self.path = path
        with contextlib.suppress(NoMatches):
            self.query_one(Input).value = path
        self.reload()

    def up(self) -> None:
        self.go(self.path.rstrip("/").rpartition("/")[0] or "/")

    def highlighted(self) -> str | None:
        """The entry under the cursor, as listed — a directory keeps its "/"."""
        item = self.query_one(ListView).highlighted_child
        return item.value if isinstance(item, ValueItem) and item.value else None

    async def is_dir(self, name: str) -> bool:
        """Whether `name` is an existing directory (or symlink to one) in this folder."""
        raise NotImplementedError

    @work(group="listing", exclusive=True)
    async def reload(self) -> None:
        self.post_message(self.Moved())
        rc, out = await self.listing()
        # NoMatches: the screen can be dismissed while a listing is in flight.
        with contextlib.suppress(NoMatches):
            self.query_one(Static).update(self.title())
            lv = self.query_one(ListView)
            # A name and nothing else: `ls` on the device is what answered
            # here, and a device is not ours to trust. An entry carrying a
            # slash — or a .. — is a path, and enter, d and n would then work
            # on something the column never showed.
            listed = [
                n for ln in out.split("\n") if (n := ln.rstrip("\r"))
                and n.strip() and "/" not in n.rstrip("/") and n.rstrip("/") not in (".", "..")
            ]
            # Directories first, then files: a phone directory has hundreds of
            # entries and the ones worth descending into are what you came for.
            names = sorted(listed, key=lambda n: (not n.endswith("/"), n.lower()))
            if rc != 0 or not names:
                items = [ValueItem("", Text(out.strip() or "empty", "red" if rc else "dim"))]
            else:
                shown = names[:FILE_ROWS]
                items = [
                    ValueItem(name, Text(name, "bold" if name.endswith("/") else ""))
                    for name in shown
                ]
                if len(names) > FILE_ROWS:
                    items.append(
                        ValueItem("", Text(f"… {len(names) - FILE_ROWS} more not shown", "dim"))
                    )
            await _replace_list_items(lv, items)

    @on(ListView.Selected)
    def entry_selected(self, event: ListView.Selected) -> None:
        event.stop()
        if not (isinstance(item := event.item, ValueItem) and item.value):
            return
        if item.value.endswith("/"):
            self.go(self.child(item.value))
        else:
            self.post_message(self.Chose(self, self.child(item.value)))

    @on(Input.Submitted)
    def path_typed(self, event: Input.Submitted) -> None:
        event.stop()
        self.go(event.value.strip() or "/")
        self.query_one(ListView).focus()


class HostList(FileList):
    """The machine adb itself runs on."""

    def __init__(self, path: str, suffix: str = "") -> None:
        super().__init__(os.path.abspath(os.path.expanduser(path)))
        self.suffix = suffix               # list only files ending in this

    def title(self) -> str:
        only = f"  [dim]{escape(self.suffix)} only[/]" if self.suffix else ""
        return f"[b]host[/]{only}"

    def go(self, path: str) -> None:
        super().go(os.path.abspath(os.path.expanduser(path)))

    def up(self) -> None:
        self.go(str(Path(self.path).expanduser().resolve().parent))

    @staticmethod
    def _scan_dir(path: str, suffix: str) -> tuple[int, str]:
        try:
            # As a context manager: an entry that raises part way through
            # otherwise leaves the directory handle open until a collection.
            with os.scandir(path) as entries:
                names = []
                for e in entries:
                    try:
                        is_dir = e.is_dir()
                    except OSError:         # one bad entry (ELOOP, ESTALE, ...)
                        continue            # is not the rest of the directory
                    if is_dir or e.name.endswith(suffix):
                        names.append(f"{e.name}/" if is_dir else e.name)
        except OSError as exc:             # the directory itself: gone, or not ours to read
            return 1, str(exc)
        return 0, "\n".join(names)

    async def listing(self) -> tuple[int, str]:
        return await asyncio.to_thread(self._scan_dir, self.path, self.suffix)

    async def delete(self, path: str) -> tuple[int, str]:
        try:
            # unlink, never rmtree: a directory raises here, which is the point.
            Path(path).unlink()
        except OSError as exc:
            return 1, str(exc)
        return 0, f"removed {path}"

    async def rename(self, path: str, name: str) -> tuple[int, str]:
        try:
            Path(path).rename(Path(path).with_name(name))
        except (OSError, ValueError) as exc:      # ValueError: nothing to rename
            return 1, str(exc)
        return 0, f"{path} -> {name}"

    async def exists(self, name: str) -> bool:
        p = Path(self.path) / name.rstrip("/")
        return p.exists() or p.is_symlink()

    async def is_dir(self, name: str) -> bool:
        return (Path(self.path) / name.rstrip("/")).is_dir()


class DeviceList(FileList):
    """The device, over whatever reaches it — adb with su, or ssh as root.

    The panel owns that difference, so this column is the same listing either
    way: `ls -pA` is understood by toybox, busybox and Darwin alike.
    """

    def __init__(self, panel: DevicePanel) -> None:
        super().__init__(panel.remote_dir)
        self.panel = panel

    def title(self) -> str:
        return (f"[b]{self.panel.kind}[/]  {escape(short_serial(self.panel.serial))}"
                f"{'  [$success]root[/]' if self.panel.root else '  [$error]no root[/]'}")

    @staticmethod
    def _safe_path(path: str) -> str:
        return f"./{path}" if path.startswith("-") else path

    async def listing(self) -> tuple[int, str]:
        return await self.panel.run(f"ls -pA {shlex.quote(self._safe_path(self.path))}")

    async def delete(self, path: str) -> tuple[int, str]:
        rc, out = await self.panel.run(f"rm -f {shlex.quote(self._safe_path(path))}")
        return rc, out.strip() or (f"delete failed (exit {rc})" if rc else f"removed {path}")

    async def rename(self, path: str, name: str) -> tuple[int, str]:
        dest = f"{path.rstrip('/').rpartition('/')[0]}/{name}"
        rc, out = await self.panel.run(
            f"mv {shlex.quote(self._safe_path(path))} {shlex.quote(self._safe_path(dest))}"
        )
        return rc, out.strip() or (f"rename failed (exit {rc})" if rc else f"{path} -> {name}")

    async def exists(self, name: str) -> bool:
        q = shlex.quote(self._safe_path(self.child(name)))
        rc, _ = await self.panel.run(f"test -e {q} || test -L {q}")
        return rc == 0

    async def is_dir(self, name: str) -> bool:
        q = shlex.quote(self._safe_path(self.child(name)))
        rc, _ = await self.panel.run(f"test -d {q}")
        return rc == 0


class FilesScreen(ModalScreen[None]):
    """Both filesystems at once: the host on the left, the device on the right.

    adb push and pull already copy whole directories; what they cannot do is
    show what is on either end, which is what this is for. Enter on a file
    sends it to the other side, so which way it goes is never a guess.
    """

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("escape,q", "close", "close"),
        # Every key here is the letter its own word is read by, as in the main
        # bar: p push, l pull, d delete, n rename, a app data, h home, r reload.
        # It was u for push and p for pull, where the p everybody reached for
        # was the one that copied the other way.
        Binding("p", "push", "push"),
        Binding("l", "pull", "pull"),
        Binding("n", "rename", "rename"),
        Binding("d", "delete", "delete"),
        Binding("a", "app_dir", "app data"),
        Binding("h", "home_dir", "home"),
        Binding("left", "focus_host", "host side"),
        Binding("right", "focus_device", "device side"),
        Binding("backspace", "up", "up"),
        Binding("r", "reload", "reload"),
    ]
    CSS = modal_css("FilesScreen", 132, 40) + """
    FilesScreen #sides { height: 1fr; }
    FilesScreen HostList { border-right: solid $panel; }
    """
    HINT = ("[dim]enter open, or send a file to the other side · p push · l pull"
            " · a app data · h home · n rename · d delete (files only)"
            " · ←/→ switch side · backspace up · r reload · esc close[/]")

    def __init__(self, panel: DevicePanel) -> None:
        super().__init__()
        self.panel = panel
        self.host = HostList(panel.local_dir)
        self.device = DeviceList(panel)
        self._busy = False

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield Static(id="where")
            with Horizontal(id="sides"):
                yield self.host
                yield self.device
            yield Static(self.HINT)

    def on_mount(self) -> None:
        self.device.query_one(ListView).focus()

    def _still_open(self) -> bool:
        return self.panel.still_attached and (not self.app.is_running or self.is_attached)

    @on(FileList.Moved)
    def moved(self) -> None:
        """Both directions, with the two directories in them.

        The keys alone never made it obvious which end was the device.
        """
        with contextlib.suppress(NoMatches):
            self.query_one("#where", Static).update(
                f"[b]pull[/] {self.panel.kind} {escape(self.device.path)}"
                f" [b]→[/] host {escape(self.host.path)}\n"
                f"[b]push[/] host {escape(self.host.path)}"
                f" [b]→[/] {self.panel.kind} {escape(self.device.path)}"
            )

    @on(FileList.Chose)
    def chose(self, event: FileList.Chose) -> None:
        self._handle_chose(event)

    @work(group="chose", exclusive=True)
    async def _handle_chose(self, event: FileList.Chose) -> None:
        if event.side is self.device and await self.device.is_dir(event.path.rsplit("/", 1)[-1]):
            if self._still_open():
                self.device.go(event.path)
            return
        if self._still_open():
            self.transfer("pull" if event.side is self.device else "push", event.path)

    def focused_side(self) -> FileList | None:
        node: object = self.focused
        while node is not None:
            if isinstance(node, FileList):
                return node
            node = getattr(node, "parent", None)
        return None

    def action_focus_host(self) -> None:
        self.host.query_one(ListView).focus()

    def action_focus_device(self) -> None:
        self.device.query_one(ListView).focus()

    def action_up(self) -> None:
        if side := self.focused_side():
            side.up()

    def action_reload(self) -> None:
        self.host.reload()
        self.device.reload()

    def action_push(self) -> None:
        if picked := self.host.highlighted():
            self.transfer("push", self.host.child(picked))

    def action_pull(self) -> None:
        if picked := self.device.highlighted():
            target = (f"{self.device.child(picked)}/" if picked.endswith("/")
                      else self.device.child(picked))
            self.transfer("pull", target)

    @work(group="app_dir", exclusive=True)
    async def action_app_dir(self) -> None:
        """Point the device column at the selected app's own data directory.

        The one directory anybody opening this is looking for, and the one
        hardest to reach by hand: on iOS it is named after a uuid that matches
        nothing you know, and on android it sits behind root.
        """
        if not self.panel.package:
            self.notify(NO_APP, severity="warning")
            return
        where = await self.panel.data_dir()
        if not self._still_open():
            return
        if where:
            self.device.go(where)
        else:
            self.notify(f"{self.panel.package}: no data directory found on the device",
                        severity="warning")

    def action_home_dir(self) -> None:
        """Point the device column back where it opened: /sdcard, or /var/mobile.

        The way out of the app's own directory, and out of wherever else
        backspace and enter ended up — both of which are several levels from
        anything, and neither of which the device side has a path bar habit
        for. Not the host's business: that column starts where the shell was.
        """
        self.device.go(self.panel.home_dir)

    def action_close(self) -> None:
        self.panel.local_dir, self.panel.remote_dir = self.host.path, self.device.path
        self.dismiss(None)

    @work(group="transfer")
    async def transfer(self, direction: str, target: str) -> None:
        if self._busy:
            return
        self._busy = True
        try:
            into = self.device.path if direction == "push" else self.host.path
            item = target.rstrip("/").rsplit("/", 1)[-1]
            dest_side = self.device if direction == "push" else self.host
            dest_name = self.side_name(dest_side)
            exists = await dest_side.exists(item)
            if not self._still_open() or dest_side.path != into:
                return
            if exists:
                if not await self.app.push_screen_wait(ConfirmScreen(
                    f"overwrite {item} on {dest_name}?", "overwrite", "cancel",
                )):
                    if self._still_open():
                        self.panel.write(
                            f"[dim]{direction} cancelled — existing {escape(item)}"
                            f" on {dest_name} not overwritten"
                        )
                    return
            else:
                if not await self.app.push_screen_wait(ConfirmScreen(
                    f"{direction} {target}",
                    f"copy it to {dest_name} {into}",
                    "cancel",
                )):
                    return
            if not self._still_open() or dest_side.path != into:
                return
            rc, out = await (self.panel.push(target, into, as_dir=True) if direction == "push"
                             else self.panel.pull(target, into))
            self.report(rc, out)
            # Whichever side received the file now shows it.
            if self._still_open():
                dest_side.reload()
        finally:
            self._busy = False

    def side_name(self, side: FileList) -> str:
        """Which of the two filesystems a path is on, for a question about it."""
        return "host" if side is self.host else self.panel.kind

    def file_at_cursor(self) -> tuple[FileList, str] | None:
        """The side in focus and the file it is pointing at, or a complaint.

        Files only. Deleting or renaming a directory here would take whatever
        is inside it with no way to look first, and a mistyped keystroke is
        not worth a subtree.
        """
        if not (side := self.focused_side()) or not (name := side.highlighted()):
            self.notify("nothing under the cursor", severity="warning")
            return None
        if name.endswith("/"):
            self.notify("directories are left alone — this works on files", severity="warning")
            return None
        return side, side.child(name)

    @work(group="edit")
    async def action_delete(self) -> None:
        """Delete the file the cursor is on, on whichever side has focus."""
        if self._busy or not (found := self.file_at_cursor()):
            return
        self._busy = True
        try:
            side, target = found
            if await side.is_dir(target.rsplit("/", 1)[-1]):
                self.notify("directories are left alone — this works on files", severity="warning")
                return
            if not self._still_open() or not await self.app.push_screen_wait(ConfirmScreen(
                    f"delete {target}", f"delete it from {self.side_name(side)}",
                    "leave it alone")):
                return
            if not self._still_open():
                return
            rc, out = await side.delete(target)
            self.report(rc, out)
            if self._still_open():
                side.reload()
        finally:
            self._busy = False

    @work(group="edit")
    async def action_rename(self) -> None:
        """Rename the file the cursor is on, in the directory it is already in."""
        if self._busy or not (found := self.file_at_cursor()):
            return
        self._busy = True
        try:
            side, target = found
            parent = side.path
            was = target.rsplit("/", 1)[-1]
            if await side.is_dir(was):
                self.notify("directories are left alone — this works on files", severity="warning")
                return
            if not self._still_open() or side.path != parent:
                return
            name = await self.app.push_screen_wait(AskScreen(
                f"rename {target}", was,
                f"the new name, in the same directory on {self.side_name(side)}"))
            if (
                not self._still_open()
                or side.path != parent
                or not (name := (name or "").strip())
                or name == was
            ):
                return
            # A name, never a path. Path.rename refuses one on the host side by
            # raising; `mv` on the device would have taken it and moved the file
            # somewhere else entirely, which is not what the question asked.
            if "/" in name or name in (".", ".."):
                self.notify("a name, not a path: this renames in place", severity="warning")
                return
            if await side.is_dir(name):
                self.notify(f"{name} is a directory here — rename would move the file"
                            " inside it, not overwrite it", severity="warning")
                return
            if side.path != parent:
                return
            exists = await side.exists(name)
            if not self._still_open() or side.path != parent:
                return
            if exists and not await self.app.push_screen_wait(ConfirmScreen(
                f"overwrite {name} on {self.side_name(side)}?", "overwrite", "cancel",
            )):
                self.panel.write(
                    f"[dim]rename cancelled — existing {escape(name)}"
                    f" on {self.side_name(side)} not overwritten"
                )
                return
            if not self._still_open() or side.path != parent:
                return
            rc, out = await side.rename(target, name)
            self.report(rc, out)
            if self._still_open():
                side.reload()
        finally:
            self._busy = False

    def report(self, rc: int, out: str) -> None:
        if rc == 0:
            self.panel.write(escape(out))
        else:
            self.panel.fail(out)


class ScriptScreen(ModalScreen[str | None]):
    """Pick one file off the host — a `frida -l` script, an apk to install.

    Directories and files ending in `suffix` only: the rest of a source tree is
    noise when what you are after is a hook script or an apk. With `pick_dir`
    the answer is a directory instead, which is how a destination is chosen —
    the files listed there are context, and enter on one is not an answer.
    """

    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("escape,q", "close", "cancel"),
        Binding("backspace", "up", "up"),
        Binding("r", "reload", "reload"),
        Binding("s", "here", "save here"),
    ]
    CSS = modal_css("ScriptScreen", 96, 32)

    def __init__(self, path: str, suffix: str = ".js", pick_dir: bool = False) -> None:
        super().__init__()
        self.side = HostList(path, suffix)
        self.pick_dir = pick_dir

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield self.side
            what = "s save here · " if self.pick_dir else ""
            yield Static(f"[dim]enter open{'' if self.pick_dir else '/pick'} · backspace up"
                         f" · {what}r reload · esc cancel[/]")

    def on_mount(self) -> None:
        self.side.query_one(ListView).focus()

    @on(FileList.Chose)
    def chose(self, event: FileList.Chose) -> None:
        # Taking a file as the destination would overwrite that file.
        if self.pick_dir:
            self.notify("s saves into the directory on screen", severity="warning")
            return
        self.dismiss(event.path)

    def check_action(self, action: str, _parameters: tuple[object, ...]) -> bool:
        # s only means something when a directory is the answer; otherwise the
        # key is listed in the help panel and does nothing when pressed.
        return self.pick_dir if action == "here" else True

    def action_here(self) -> None:
        if not Path(self.side.path).expanduser().is_dir():
            self.notify("not a directory", severity="warning")
            return
        self.dismiss(self.side.path)

    def action_up(self) -> None:
        self.side.up()

    def action_reload(self) -> None:
        self.side.reload()

    def action_close(self) -> None:
        self.dismiss(None)


class Script(NamedTuple):
    slug: str        # owner/project, which is what --codeshare takes
    title: str
    likes: str
    about: str


def parse_codeshare(page: str) -> tuple[list[Script], int]:
    """Scripts listed on one codeshare page, and how many pages the pager has.

    Split per <article> first: a single regex over the whole page lets one
    entry missing a field swallow the next entry's.
    """
    scripts = []
    for raw in page.split("<article>")[1:]:
        block = raw.partition("</article>")[0]
        # The slug comes from the URL, never from the heading: the display
        # title has spaces and capitals, and --codeshare would not find it.
        # Word characters, dots and dashes only — this is a page off the
        # internet, and the slug goes into an argument list: anything with a
        # space in it would arrive at frida as two arguments, of which the
        # second was never ours.
        pat = r'href="[^"]*?/@([A-Za-z0-9_][A-Za-z0-9_.-]*)/([A-Za-z0-9_][A-Za-z0-9_.-]*)/?"'
        if not (m := re.search(pat, block)) or ".." in m.group(1) or ".." in m.group(2):
            continue
        title = re.search(r"<h2>.*?>([^<]*)</a>", block, re.DOTALL)
        likes = re.search(r"thumbs-o-up[^>]*></i>\s*([^<|]+)", block)
        about = re.search(r"<p>(.*?)</p>", block, re.DOTALL)
        scripts.append(Script(
            f"{m.group(1)}/{m.group(2)}",
            unescape(title.group(1)).strip() if title else m.group(2),
            likes.group(1).strip() if likes else "?",
            " ".join(unescape(about.group(1)).split()) if about else "",
        ))
    pages = max([1, *(int(n) for n in re.findall(r'href="[^"]*?\?page=(\d+)"', page))])
    return scripts, pages


class CodeshareScreen(ModalScreen[str | None]):
    """Browse and search codeshare.frida.re, returning an owner/project slug.

    Browsing is paged by the site itself (?page=N). Search is not: it answers
    with every hit in one response — hundreds of them for a word like "root" —
    so those are cut into pages here and the response is kept, not refetched.
    """

    BINDINGS: ClassVar[list[BindingType]] = [
        # The plain letters reach here only when the list has focus — the
        # search box swallows them — which is how the file browsers work too.
        Binding("escape,q", "close", "cancel"),
        Binding("right,ctrl+n", "next", "next page"),
        Binding("left,ctrl+b", "prev", "back a page"),
        Binding("r,ctrl+r", "reload", "reload"),
    ]
    CSS = modal_css("CodeshareScreen", 110, 33) + """
    CodeshareScreen ListView {
        height: 1fr; max-height: 100%; scrollbar-size: 0 0; overflow-y: auto;
    }
    """

    def __init__(self, needle: str = "") -> None:
        super().__init__()
        self.needle = needle
        self.page = 1
        self.pages = 1
        self.found: list[Script] = []
        self.found_for: str | None = None
        self.browse_pages: dict[int, list[Script]] = {}
        self.site_pages = 1

    def compose(self) -> ComposeResult:
        with Vertical(id="box"):
            yield Static(id="where")
            yield Input(value=self.needle, placeholder="search codeshare…", id="needle")
            yield NavListView(id="hits")
            yield Static("[dim]enter pick · type + enter search · → next page · ← back"
                         " · r reload · esc cancel[/]")

    def on_mount(self) -> None:
        self.query_one("#hits", ListView).focus()
        self.load()

    @on(Input.Submitted, "#needle")
    def search(self, event: Input.Submitted) -> None:
        self.needle, self.page = event.value.strip(), 1
        self.browse_pages.clear()
        self.query_one("#hits", ListView).focus()
        self.load()

    @work(group="codeshare", exclusive=True)
    async def load(self) -> None:
        if (scripts := await self.fetch()) is None:
            return
        if self.needle:
            # Ceiling division without importing math for one line.
            self.pages = max(1, -(-len(scripts) // CODESHARE_PAGE))
            self.page = min(self.page, self.pages)
            window = scripts[(self.page - 1) * CODESHARE_PAGE:self.page * CODESHARE_PAGE]
        else:
            self.pages = self.site_pages
            self.page = min(self.page, self.pages)
            window = scripts
        with contextlib.suppress(NoMatches):
            self.query_one("#where", Static).update(
                f"[b]{escape(self.label())}[/]  ·  page {self.page}/{self.pages}"
                f"  ·  {len(scripts)} scripts"
            )
            lv = self.query_one("#hits", ListView)
            entries = window or [Script("", "nothing here", "", "")]
            items: list[ValueItem] = []
            for s in entries:
                about_line = s.about.splitlines()[0][:95] if s.about else ""
                items.append(ValueItem(s.slug, Text.assemble(
                    (s.slug or s.title, "bold"), (f"  ♥{s.likes}" if s.likes else ""),
                    ("\n  " + about_line, "dim") if about_line else "",
                )))
            await _replace_list_items(lv, items)

    async def _fetch_html(self, url: str) -> str | None:
        with contextlib.suppress(NoMatches):
            self.query_one("#where", Static).update(f"[dim]fetching {escape(self.label())}…[/]")
        rc, out = await sh(
            "curl", "-fsSL", "--proto", "=https", "--proto-redir", "=https",
            "--max-redirs", "5", "--max-filesize", "5242880", "--", url, timeout=30,
        )
        if rc != 0:
            with contextlib.suppress(NoMatches):
                await _replace_list_items(
                    self.query_one("#hits", ListView),
                    [ValueItem("", Text(out.strip()[:200] or "fetch failed", "red"))],
                )
                self.query_one("#where", Static).update(
                    f"[red]codeshare unreachable[/]  [dim]{escape(url)}[/]"
                )
            return None
        return out

    async def fetch(self) -> list[Script] | None:
        """Scripts for the current query and page, or None if the fetch failed.

        A search answers with every hit at once, so it is kept and paged from
        memory; only a new query, or ctrl+r, goes back to the site. An empty
        list is a real answer — codeshare says "no results" with a page that
        parses to nothing — and is drawn as such rather than as an error.
        """
        if self.needle and self.found_for == self.needle:
            return self.found
        if self.needle:
            url = f"{CODESHARE}/search/?query={quote(self.needle, safe='')}"
            if (out := await self._fetch_html(url)) is None:
                return None
            scripts, _ = parse_codeshare(out)
            self.found, self.found_for = scripts, self.needle
            return scripts

        if self.page not in self.browse_pages and self.page <= self.site_pages:
            if (out := await self._fetch_html(f"{CODESHARE}/browse?page={self.page}")) is None:
                return None
            scripts, site_pages = parse_codeshare(out)
            fresh = not self.browse_pages
            if scripts:
                site_pages = max(site_pages, self.page)
            self.site_pages = site_pages if fresh else max(site_pages, self.site_pages)
            if not scripts and self.page > self.site_pages:
                self.page = self.site_pages
                return await self.fetch()
            self.browse_pages[self.page] = scripts
        return self.browse_pages.get(self.page, [])

    def label(self) -> str:
        return f"search {self.needle}" if self.needle else "browse"

    @on(ListView.Selected, "#hits")
    def picked(self, event: ListView.Selected) -> None:
        if isinstance(item := event.item, ValueItem) and item.value:
            self.dismiss(item.value)

    def action_next(self) -> None:
        if self.page < self.pages:
            self.page += 1
            self.load()

    def action_prev(self) -> None:
        if self.page > 1:
            self.page -= 1
            self.load()

    def action_reload(self) -> None:
        self.found_for = None            # force the download again
        self.browse_pages.clear()
        self.site_pages = max(self.site_pages, self.page)
        self.load()

    def action_close(self) -> None:
        self.dismiss(None)


def highlight_strip(strip: Strip, start_col: int, end_col: int) -> Strip:
    """Apply inverse highlight style to a column slice of a Strip."""
    cell_len = strip.cell_length
    if cell_len == 0 or start_col >= end_col:
        return strip
    start = max(0, min(start_col, cell_len))
    end = max(0, min(end_col, cell_len))
    if start >= end:
        return strip
    if start == 0 and end == cell_len:
        return strip.apply_style(Style(reverse=True))

    cuts: list[int] = []
    if start > 0:
        cuts.append(start)
    if end < cell_len:
        cuts.append(end)
    cuts.append(cell_len)

    parts = list(strip.divide(cuts))
    sel_idx = 1 if start > 0 else 0
    parts[sel_idx] = parts[sel_idx].apply_style(Style(reverse=True))
    return Strip.join(parts)


class LogPane(RichLog, _SelectMixin):
    """Device output log with native text selection and copy-on-select."""

    allow_select = False

    def render_line(self, y: int) -> Strip:
        strip = super().render_line(y)
        if not self.has_selection or not (sel := self.selection_bounds):
            return strip
        x0, y0, x1, y1 = sel
        line_idx = self.scroll_offset.y + y
        if line_idx < y0 or line_idx > y1:
            return strip
        sx = self.scroll_offset.x
        if y0 == y1:
            return highlight_strip(strip, x0 - sx, x1 - sx)
        if line_idx == y0:
            return highlight_strip(strip, x0 - sx, strip.cell_length)
        if line_idx == y1:
            return highlight_strip(strip, 0, x1 - sx)
        return highlight_strip(strip, 0, strip.cell_length)

    def get_selected_text(self) -> str:
        if not self.has_selection or not (sel := self.selection_bounds):
            return ""
        x0, y0, x1, y1 = sel
        if not self.lines or y0 >= len(self.lines):
            return ""
        y0 = max(0, y0)
        if y1 >= len(self.lines):
            y1 = len(self.lines) - 1
            x1 = self.lines[y1].cell_length
        extracted: list[str] = []
        for y in range(y0, y1 + 1):
            strip = self.lines[y]
            if y0 == y1:
                extracted.append(strip.crop(x0, x1).text.rstrip())
            elif y == y0:
                extracted.append(strip.crop(x0).text.rstrip())
            elif y == y1:
                extracted.append(strip.crop(0, x1).text.rstrip())
            else:
                extracted.append(strip.text.rstrip())
        return "\n".join(extracted).strip("\n")

    def write(self, *args: Any, **kwargs: Any) -> Any:
        before = getattr(self, "_start_line", 0)
        res = super().write(*args, **kwargs)
        if (
            (dropped := getattr(self, "_start_line", 0) - before) > 0
            and self.selection_start is not None
            and self.selection_end is not None
        ):
            (sx, sy), (ex, ey) = self.selection_start, self.selection_end
            sy -= dropped
            ey -= dropped
            if max(sy, ey) < 0:
                self.clear_selection()
            else:
                self.selection_start = (sx, sy) if sy >= 0 else (0, 0)
                self.selection_end = (ex, ey) if ey >= 0 else (0, 0)
        return res

    def clear(self) -> LogPane:
        self.clear_selection()
        super().clear()
        return self

    def _mouse_cell(self, event: events.MouseEvent) -> tuple[int, int]:
        adj_x = event.x - self.content_offset.x
        adj_y = event.y - self.content_offset.y
        h = max(1, self.scrollable_content_region.height)
        return (
            self.scroll_offset.x + max(0, adj_x),
            self.scroll_offset.y + max(0, min(adj_y, h - 1)),
        )

    def on_mouse_down(self, event: events.MouseDown) -> None:
        if event.button != 1:
            return
        adj_y = event.y - self.content_offset.y
        h = max(1, self.scrollable_content_region.height)
        if adj_y < 0 or adj_y >= h:
            return
        self._begin_mouse_select(self._mouse_cell(event))

    def on_mouse_move(self, event: events.MouseMove) -> None:
        if not self._selecting:
            return
        adj_y = event.y - self.content_offset.y
        h = max(1, self.scrollable_content_region.height)
        if adj_y < 0:
            self.scroll_relative(y=-max(1, -adj_y), animate=False, immediate=True)
        elif adj_y >= h:
            self.scroll_relative(y=max(1, adj_y - h + 1), animate=False, immediate=True)
        self.selection_end = self._mouse_cell(event)
        self.refresh()

    def on_mouse_up(self, event: events.MouseUp) -> None:
        if not self._selecting:
            return
        self._finish_mouse_select(self._mouse_cell(event))

    def _scroll_select(self, event: events.MouseEvent, step: int) -> None:
        if self._selecting:
            self.scroll_relative(y=step, animate=False, immediate=True)
            _, y = self._mouse_cell(event)
            self.selection_end = (self.selection_end[0] if self.selection_end else 0, y)
            self.refresh()
            event.stop()
            event.prevent_default()

    def on_mouse_scroll_up(self, event: events.MouseScrollUp) -> None:
        self._scroll_select(event, -3)

    def on_mouse_scroll_down(self, event: events.MouseScrollDown) -> None:
        self._scroll_select(event, 3)

    def on_key(self, event: events.Key) -> None:
        if event.key.lower() == "escape" and self.has_selection:
            self.clear_selection()
            event.stop()
            event.prevent_default()


class StreamPane(Vertical):
    """A tabbed device log stream (logcat / ios syslog) with live keyword filtering."""

    can_focus = False

    def __init__(
        self,
        panel: DevicePanel,
        stream_name: str,
        label: str = "",
        filter_text: str = "",
        pane_id: str | None = None,
    ) -> None:
        super().__init__(id=pane_id or f"stream-{panel.uid}")
        self.panel = panel
        self.stream_name = stream_name
        self.label = label or stream_name
        self.filter_text = filter_text.strip()
        self.starting = False
        self.exited: int | None = None
        self._open = True
        self._resizing = False
        self._raw: deque[str] = deque(maxlen=2000)
        self._matched: deque[bool] = deque(maxlen=2000)
        self._shown: int = 0
        self._filter_timer: Timer | None = None
        hist = getattr(panel.mob, "filter_history", None)
        self._history: list[str] | None = hist
        self._history_idx = len(hist) if hist is not None else 0
        self._draft: str | None = None

    @property
    def running(self) -> bool:
        return self._open

    @property
    def tab_name(self) -> str:
        return self.stream_name

    @property
    def log_view(self) -> LogPane:
        return self.query_one(".stream-log", LogPane)

    @property
    def filter_input(self) -> Input:
        return self.query_one(".stream-filter-input", Input)

    def compose(self) -> ComposeResult:
        self.border_title = f" {escape(self.label)} "
        with Horizontal(classes="stream-filter-bar"):
            yield Static("[dim]/[/]", classes="stream-filter-icon")
            yield Input(
                value=self.filter_text,
                placeholder="filter log… (enter/esc done)",
                classes="stream-filter-input",
            )
            yield Static("", classes="stream-filter-count")
        yield LogPane(markup=False, wrap=True, max_lines=2000, classes="stream-log")

    def on_mount(self) -> None:
        self._rebuild_view()
        self._update_border_subtitle()
        if self.panel.active_pane is self and self._open:
            with contextlib.suppress(NoMatches):
                self.log_view.focus()

    def _live_count(self) -> int:
        return len(self.panel._live_panes()) if hasattr(self.panel, "_live_panes") else 1

    def _update_border_subtitle(self) -> None:
        hint = "f6/f7: switch" if self._live_count() > 1 else ""
        if self.exited is not None:
            parts = ["ended · × close"]
        else:
            parts = ["/: filter · k: clear"]
        if hint:
            parts.append(hint)
        self.border_subtitle = f" [dim]{' · '.join(parts)}[/] "

    def _update_filter_ui(self) -> None:
        total = len(self._raw)
        if self.filter_text:
            msg = f"[cyan]{self._shown}/{total}[/]"
        else:
            msg = f"[dim]{total}[/]" if total else ""
        with contextlib.suppress(NoMatches):
            self.query_one(".stream-filter-count", Static).update(msg)

    def append_lines(self, lines: list[str]) -> None:
        if not lines:
            return
        if self._raw.maxlen and len(lines) >= self._raw.maxlen:
            self._raw.extend(lines[-self._raw.maxlen:])
            if self._filter_timer is None:
                self._rebuild_view()
            return
        self._raw.extend(lines)
        if self._filter_timer is not None:
            return
        kw = self.filter_text.lower()
        matched: list[str] = []
        for ln in lines:
            hit = not kw or kw in ln.lower()
            if len(self._matched) == self._matched.maxlen and self._matched[0]:
                self._shown -= 1
            self._matched.append(hit)
            if hit:
                self._shown += 1
                matched.append(ln)
        if matched:
            with contextlib.suppress(NoMatches):
                self.log_view.write(format_log_lines(matched, self.filter_text))
        self._update_filter_ui()

    def _rebuild_view(self) -> None:
        self._filter_timer = None
        kw = self.filter_text.lower()
        self._matched.clear()
        self._shown = 0
        matched: list[str] = []
        for ln in self._raw:
            hit = not kw or kw in ln.lower()
            self._matched.append(hit)
            if hit:
                self._shown += 1
                matched.append(ln)
        with contextlib.suppress(NoMatches):
            lv = self.log_view
            lv.clear()
            if matched:
                lv.write(format_log_lines(matched, self.filter_text))
        self._update_filter_ui()

    def focus_filter(self) -> None:
        if self._history is not None:
            self._history_idx = len(self._history)
        self._draft = None
        with contextlib.suppress(NoMatches):
            inp = self.filter_input
            inp.focus()
            inp.action_end()

    def _stop_filter_timer(self) -> None:
        if self._filter_timer is not None:
            self._filter_timer.stop()
            self._filter_timer = None

    def clear(self) -> None:
        self._stop_filter_timer()
        self._raw.clear()
        self._matched.clear()
        self._shown = 0
        with contextlib.suppress(NoMatches):
            self.log_view.clear()
        self._update_filter_ui()

    def mark_ended(self, code: int = 0) -> None:
        self.exited = code
        self._update_border_subtitle()
        self.panel._sync_tabs()

    def stop(self, *, sync: bool = True) -> None:
        if not self._open:
            return
        self._open = False
        self._stop_filter_timer()
        self.panel.stop_stream(self.stream_name)
        _clear_pane_resize(self)
        self.panel._pane_closed(self)

    @on(Input.Changed, ".stream-filter-input")
    def _filter_changed(self, event: Input.Changed) -> None:
        event.stop()
        self._stop_filter_timer()
        self.filter_text = event.value.strip()
        self.panel.log_filter = self.filter_text
        if len(self._raw) >= 200 and self.is_attached and self.app.is_running:
            self._filter_timer = self.set_timer(0.15, self._rebuild_view)
        else:
            self._rebuild_view()

    @on(Input.Submitted, ".stream-filter-input")
    def _filter_submitted(self, event: Input.Submitted) -> None:
        event.stop()
        if self._filter_timer is not None:
            self._stop_filter_timer()
            self._rebuild_view()
        clean = event.value.strip()
        push_history(self._history, clean)
        if self._history is not None:
            self._history_idx = len(self._history)
        self._draft = None
        with contextlib.suppress(NoMatches):
            self.log_view.focus()

    def on_leave(self) -> None:
        if not self._resizing:
            self.set_class(False, "-hover-divider")

    def on_mouse_down(self, event: events.MouseDown) -> None:
        if event.button == 1:
            _begin_pane_resize(self, event)

    def on_mouse_move(self, event: events.MouseMove) -> None:
        if not _move_pane_resize(self, event):
            self.set_class(_pane_on_divider(self, event), "-hover-divider")

    def on_mouse_up(self, event: events.MouseUp) -> None:
        _end_pane_resize(self, event)

    def on_key(self, event: events.Key) -> None:
        with contextlib.suppress(NoMatches):
            inp = self.filter_input
            if self.screen.focused is inp:
                if event.key == "escape":
                    self.log_view.focus()
                    event.stop()
                    event.prevent_default()
                elif event.key in ("up", "down"):
                    self._history_idx, self._draft = step_input_history(
                        inp, self._history, self._history_idx, self._draft,
                        -1 if event.key == "up" else 1,
                    )
                    event.stop()
                    event.prevent_default()


class DevicePanel(Vertical):
    """One attached device: stats, a log, and a pty for whatever is running.

    Everything that is not the device family lives here — the log, the stats
    line, the streams, the pty, what the panel is pointed at — and a
    subclass says how that family is actually reached. frida is shared too:
    the server has to match the local client whatever the device is, it comes
    from the same releases, and only the path it goes to, the name of its
    architecture and how a shell is opened differ between an Android phone and
    a jailbroken iPhone.
    """

    can_focus = True
    kind = "device"                 # the family, as the interface names it
    installs = ""                   # what the installer picks off the host
    home_dir = "/"                  # where the file browser opens on the device
    staging_dir = ""                # where a copy the device refuses is landed first
    server_path = ""                # where frida-server lives on the device
    server_junk = ""                # what frida-server leaves beside itself
    frida_platform = ""             # what the frida releases call this family
    frida_ps = ""                   # a device command printing frida-server's pid
    # What a pid looks like in that command's output. Android's pgrep prints
    # bare pids; iOS asks for the whole process table and picks its line here,
    # because grep is not on every phone — see IOS_PS.
    frida_re = r"^\s*(\d+)\b"
    mirror_tool = ""                # what mirrors the screen into a window
    log_stream = "log"              # what this family calls its log

    def __init__(self, serial: str, app: MOABile) -> None:
        super().__init__(classes="panel")
        self.serial = serial
        self.mob = app
        # Nothing here outlives the run. A file remembering which app was
        # being poked at, and which account reaches the phone, is a record of
        # the work sitting on the machine afterwards — and this is a tool for
        # leaving nothing behind, on the device or off it.
        self.package: str | None = None
        self.frida_args: str = ""
        self.objection_args: str = ""
        self.remote_dir: str = self.home_dir
        self.local_dir: str = str(Path.cwd())
        self.script_dir: str = str(Path.cwd())
        self.props: dict[str, str] = {}
        # Which readings the status poll has already reported on: see say_once().
        self._said: set[str] = set()
        self.packages: list[str] = []
        self.root = False
        self.mirror: subprocess.Popen | None = None
        self._mirror_err: deque[str] = deque(maxlen=4)
        self._mirror_drainer: threading.Thread | None = None
        self._mirror_starting = False
        self._log_busy = False
        self.streams: dict[str, asyncio.subprocess.Process] = {}
        # A line filter for the log stream, where narrowing it to one process
        # is this side's job rather than the tool's: see IosPanel.log_command.
        self.log_keep = ""
        self.log_filter: str = ""
        self.log_history: list[str] = []
        self._detected_server_path: str | None = None
        self.frida_version: str | None = None
        # Streams asked for whose process is not up yet. The spawn is a worker,
        # so without this a second keypress starts a second logcat and the
        # first is left running with nothing holding it — the trap
        # TerminalPane.starting covers on the other side of the panel.
        self.starting: set[str] = set()
        self._panes: list[TerminalPane | StreamPane] = []
        self._active_pane: TerminalPane | StreamPane | None = None
        self.stream_panes: dict[str, StreamPane] = {}
        self._pane_seq: int = 0
        self._split: tuple[int, int] | None = None
        self._shutting_down = False
        self._frida_lock = asyncio.Lock()
        self._last_download_err: str | None = None

    def compose(self) -> ComposeResult:
        # The serial and what the device is live in the panel's own border, so
        # every row inside it belongs to the work rather than to the label.
        self.border_title = escape(short_serial(self.serial))
        self.border_subtitle = "reading device…"
        yield Static(id=f"stats-{self.uid}")
        # The command log is the panel; a tool like frida or objection opens
        # underneath it, so the log of what was run stays visible while the
        # REPL is up.
        # markup=False on purpose: everything is written as a Text object, so a
        # subprocess line containing "[/]" cannot be parsed as markup and crash.
        yield LogPane(id=f"log-{self.uid}", markup=False, wrap=True, max_lines=2000)
        base = TerminalPane(self)
        self._panes = [base]
        self._active_pane = base
        yield base
        yield HorizontalScroll(id=f"tabs-{self.uid}", classes="tool-tabs")

    @property
    def uid(self) -> str:
        """Widget-id-safe form of the serial."""
        return re.sub(r"[^A-Za-z0-9_-]", "_", self.serial)

    @property
    def term(self) -> TerminalPane:
        if isinstance(self._active_pane, TerminalPane):
            return self._active_pane
        for p in self._panes:
            if isinstance(p, TerminalPane):
                return p
        return self.query_one(TerminalPane)

    @property
    def panes(self) -> list[TerminalPane | StreamPane]:
        if self._panes:
            return list(self._panes)
        with contextlib.suppress(NoMatches):
            return [self.query_one(TerminalPane)]
        return []

    @property
    def active_pane(self) -> TerminalPane | StreamPane | None:
        return self._active_pane

    def active_stream_pane(self) -> StreamPane | None:
        if isinstance(self._active_pane, StreamPane) and self._active_pane.running:
            return self._active_pane
        for p in self._panes:
            if isinstance(p, StreamPane) and p.running:
                return p
        return None

    def _live_panes(self) -> list[TerminalPane | StreamPane]:
        return [p for p in self._panes if p.running or p.starting]

    def _main_log(self) -> LogPane | None:
        with contextlib.suppress(NoMatches):
            return self.query_one(f"#log-{self.uid}", LogPane)
        return None

    def _refresh_app_bindings(self) -> None:
        with contextlib.suppress(AttributeError):
            self.mob.refresh_bindings()

    def _apply_split(self, log_h: int, term_h: int) -> None:
        self._split = (log_h, term_h)
        if (log_pane := self._main_log()) is not None:
            log_pane.styles.height = f"{log_h}fr"
        if self._active_pane is not None:
            self._active_pane.styles.height = f"{term_h}fr"

    def _reset_split(self) -> None:
        self._split = None
        if (log_pane := self._main_log()) is not None:
            log_pane.styles.height = None
        for p in self._panes:
            p.styles.height = None

    def _resize_pane_to(self, pane: TerminalPane | StreamPane, screen_y: int) -> None:
        if (log_pane := self._main_log()) is None:
            return
        total_h = log_pane.region.height + pane.region.height
        if total_h <= 2:
            return
        min_log = min(3, max(1, total_h // 3))
        min_term = min(6, max(2, total_h - min_log))
        max_term = max(min_term, total_h - min_log)
        pane_h = max(min_term, min(pane.region.bottom - screen_y, max_term))
        log_h = max(1, total_h - pane_h)
        self._apply_split(log_h, pane_h)

    def _sync_tabs(self) -> None:
        with contextlib.suppress(NoMatches):
            bar = self.query_one(f"#tabs-{self.uid}", HorizontalScroll)
            live = self._live_panes()
            existing = list(bar.query(ToolTab))
            if existing and [t.pane for t in existing] == live:
                for idx, tab in enumerate(existing, 1):
                    tab.sync(idx, tab.pane is self._active_pane)
                return
            bar.remove_children()
            if live:
                bar.mount(*[
                    ToolTab(self, pane, idx, pane is self._active_pane)
                    for idx, pane in enumerate(live, 1)
                ])

    def select_pane(self, pane: TerminalPane | StreamPane) -> None:
        if pane not in self._panes:
            return
        self._active_pane = pane
        for p in self._panes:
            active = p is pane
            p.set_class(not active, "-inactive")
            if not active:
                _clear_pane_resize(p)
                p.styles.height = None
                if isinstance(p, TerminalPane):
                    p.clear_selection()
                else:
                    with contextlib.suppress(NoMatches):
                        p.log_view.clear_selection()
        if self._split is not None:
            self._apply_split(*self._split)
        else:
            pane.styles.height = None
        self._sync_tabs()
        pane._update_border_subtitle()
        self._refresh_app_bindings()
        if pane.is_attached and pane.running:
            if isinstance(pane, StreamPane):
                with contextlib.suppress(NoMatches):
                    pane.log_view.focus()
            else:
                pane.focus()

    def cycle_pane(self, delta: int) -> None:
        live = self._live_panes()
        if len(live) <= 1:
            return
        idx = live.index(self._active_pane) if self._active_pane in live else 0
        self.select_pane(live[(idx + delta) % len(live)])

    def _pane_started(self, pane: TerminalPane | StreamPane) -> None:
        if pane not in self._panes:
            self._panes.append(pane)
        if not self.has_class("running"):
            self._reset_split()
            self.set_class(True, "running")
        self.select_pane(pane)

    def _pane_closed(self, pane: TerminalPane | StreamPane) -> None:
        live = [p for p in self._panes if p is not pane and (p.running or p.starting)]
        remove_pane = (
            isinstance(pane, StreamPane)
            or any(p is not pane and isinstance(p, TerminalPane) for p in self._panes)
        )
        if live:
            idx = self._panes.index(pane) if pane in self._panes else 0
            if remove_pane:
                if pane in self._panes:
                    self._panes.remove(pane)
                if pane.is_attached:
                    pane.remove()
            next_pane = (
                live[min(idx, len(live) - 1)]
                if self._active_pane is pane or self._active_pane not in live
                else self._active_pane
            )
            assert next_pane is not None
            self.select_pane(next_pane)
            return
        keep = next((p for p in self._panes if isinstance(p, TerminalPane)), None)
        for p in list(self._panes):
            if p is not keep:
                if isinstance(p, TerminalPane):
                    p._close_fd()
                if p.is_attached:
                    p.remove()
        self._panes = [keep] if keep is not None else []
        self._active_pane = keep
        if keep is not None:
            keep.set_class(False, "-inactive")
        self._reset_split()
        self.set_class(False, "running")
        self._sync_tabs()
        self._refresh_app_bindings()
        if self.is_attached:
            self.focus()

    def on_key(self, event: events.Key) -> None:
        if event.key in ("f6", "f7") and len(self._live_panes()) > 1:
            self.cycle_pane(-1 if event.key == "f6" else 1)
            event.stop()
            event.prevent_default()

    @property
    def still_attached(self) -> bool:
        return not self._shutting_down and (
            not getattr(self.mob, "is_running", False) or self.is_attached
        )

    def start_tool(self, argv: list[str], label: str = "") -> None:
        """Start a tool in this panel's pane, opening a new tab if one is running.

        Every caller gets here after a modal or a device round trip, and the
        cable can come out in between — which takes the panel and the pane
        inside it with it. NoMatches: there is nothing left to look up, and
        nowhere left to say so either.
        """
        if self._shutting_down:
            return
        with contextlib.suppress(NoMatches):
            idle = next(
                (p for p in self._panes
                 if isinstance(p, TerminalPane) and not p.running and not p.starting),
                None,
            )
            if idle is not None:
                self._panes.remove(idle)
                self._panes.append(idle)
                idle.start(argv, label)
                return
            self._pane_seq += 1
            pane = TerminalPane(self, pane_id=f"term-{self.uid}-{self._pane_seq}")
            self.mount(pane, before=self.query_one(f"#tabs-{self.uid}"))
            self._panes.append(pane)
            pane.start(argv, label)

    def write(self, markup: str) -> None:
        """Log one of our own messages, with markup."""
        try:
            self.emit(Text.from_markup(markup))
        except MarkupError:
            self.emit(Text(markup))

    def say_stats(self, arrived: bool, out: str, how: str) -> None:
        """Whether the poll's readings came back, said once when they did not.

        A row of ? with no reason is the hardest thing in here to tell apart: a
        device that has gone away reads exactly like one whose own tools
        refused. Shared rather than written per family — the android side went
        without it for a long time precisely because it was written twice.
        """
        if arrived:
            self.said_ok("stats")
        else:
            self.say_once("stats",
                          f"stats unavailable: {out.strip()[:200] or f'no output {how}'}")

    def say_once(self, key: str, message: str, quiet: bool = False) -> None:
        """Report something the status poll would otherwise repeat forever.

        The poll runs every few seconds, so a phone that cannot answer one of
        its questions would fill the log with the same line — and reporting
        nothing at all is how a ? with no explanation happened in the first
        place. Once per reading, until that reading works again.

        Once per *key*, not per message: ssh folds the far end's stderr in
        wherever it arrives, so the same failure came back with its lines in a
        different order each poll — and a red toast every three seconds is
        worse than the missing number it was about. quiet is for the readings
        that are not failures at all: a phone reached over usb has no address
        to report, and there is nothing there to fix.
        """
        if key in self._said:
            return
        self._said.add(key)
        if quiet:
            self.write(f"[yellow]{escape(message)}")
        else:
            self.fail(message)

    def said_ok(self, key: str) -> None:
        """That reading works again: let its next failure be reported."""
        self._said.discard(key)

    def say_again(self) -> None:
        """Let every reading report itself again.

        Saying something once is about a poll repeating itself, not about a
        failure being old news forever. Point the panel at another account or
        another address and what it said about the last one is not an answer
        about this one — and a change made to fix something is exactly when
        whether it worked has to be on screen.
        """
        self._said.clear()

    def fail(self, message: str) -> None:
        """Log a failure and put it on screen.

        A red line in the log of a panel that is scrolled out of view is a
        silent failure, and these are the ones worth interrupting for. Plain
        text, never markup: half of these messages are device output.
        """
        self.emit(Text(message, "red"))
        self.mob.notify(message, title=self.serial, severity="error")

    def emit(self, text: Text) -> None:
        if plain := text.plain:
            for line in plain.splitlines():
                self.log_history.append(line)
            if len(self.log_history) > 10000:
                del self.log_history[:-10000]
        # is_attached, not is_mounted: see TerminalPane._spawn.
        if not self.is_attached:
            return
        # NoMatches: the panel was removed while a stream was still writing.
        with contextlib.suppress(NoMatches):
            self.query_one(f"#log-{self.uid}", RichLog).write(text)

    # ------------------------------------------------------------ per family

    async def run(self, script: str, timeout: float = 15, root: bool = True) -> tuple[int, str]:
        """Run a shell command on the device, as root unless told otherwise."""
        raise NotImplementedError

    async def copy_in(self, local: str, remote: str) -> tuple[int, str]:
        """Copy host -> device with this family's tool, as the login user.

        The plain copy under push(), which is where the fallback lives:
        adb push, or scp down the tunnel. (exit code, what to report).
        """
        raise NotImplementedError

    @property
    def can_stage(self) -> bool:
        """Whether a refused copy is worth trying again through root.

        Root on android, a login that is not already root on ios; on a device
        with neither there is nothing staging could do that the copy did not.
        """
        raise NotImplementedError

    async def push(
        self, local: str, remote: str, *, as_dir: bool = False,
    ) -> tuple[int, str]:
        """Copy host -> device, through root where the plain copy is refused.

        Neither adb push nor scp is root even where the shell is, and the app's
        own directory and where frida-server goes are exactly what this is
        pointed at — the file browser's a key opens one of them. Only on
        failure, and only where there is a root to stage through: staging every
        transfer would copy each one twice for the sake of the one that needs
        it. One method for both families, so the key does one thing whichever
        device it is pressed on.
        """
        rc, out = await self.copy_in(local, remote)
        if rc != 0 and self.can_stage:
            return await self.push_as_root(local, remote, as_dir=as_dir)
        if rc != 0 and not self.can_stage and (
            not_there(out) or "does not exist" in out.lower()
        ):
            target_dir = remote.rstrip("/") if as_dir else remote.rpartition("/")[0]
            if target_dir:
                await self.run(f"mkdir -p -- {shlex.quote(target_dir)}", root=False)
                return await self.copy_in(local, remote)
        return rc, out

    async def push_as_root(
        self, local: str, remote: str, *, as_dir: bool = False,
    ) -> tuple[int, str]:
        """Land the file where the login user can write, then move it as root."""
        name = Path(local).name
        if not name:
            return 1, "invalid path"
        token = f"{os.getpid()}-{secrets.token_hex(4)}"
        staged = f"{self.staging_dir}/.moabile-{token}"
        dest = f"{remote.rstrip('/')}/{name}" if as_dir else (remote.rstrip("/") or "/")
        staged_q, dest_q = shlex.quote(staged), shlex.quote(dest)
        moved = False
        try:
            rc, out = await self.copy_in(local, staged)
            if rc != 0:
                return rc, out
            parent = dest.rpartition("/")[0]
            if parent:
                await self.run(f"mkdir -p -- {shlex.quote(parent)}")
            if Path(local).is_dir() and dest.strip("/"):
                bak_q = shlex.quote(f"{dest.rstrip('/')}.moabile-old-{token}")
                move = (
                    f"if [ -e {dest_q} ] || [ -L {dest_q} ]; then "
                    f"mv -- {dest_q} {bak_q} && {{ "
                    f"if mv -- {staged_q} {dest_q}; then rm -rf -- {bak_q}; "
                    f"else rm -rf -- {dest_q}; mv -- {bak_q} {dest_q}; false; fi; }}; "
                    f"else mv -- {staged_q} {dest_q}; fi"
                )
            else:
                move = (
                    f"if [ -d {dest_q} ]; then "
                    "printf '%s\\n' 'destination is a directory' >&2; false; "
                    f"else mv -- {staged_q} {dest_q}; fi"
                )
            rc, out = await self.run(move, timeout=600)
            if rc != 0:
                return rc, out.strip() or f"could not move {staged} to {dest}"
            moved = True
            return 0, f"{local} -> {dest} (staged in {self.staging_dir}, moved as root)"
        finally:
            if not moved:
                # Never leave the staged copy behind: it is the whole file, sitting
                # in a directory nobody asked for it to be in.
                with contextlib.suppress(Exception):
                    rc_rm, _ = await self.run(f"rm -rf -- {staged_q}", root=False)
                    if rc_rm != 0 and self.root:
                        await self.run(f"rm -rf -- {staged_q}")

    async def pull(self, remote: str, local: str) -> tuple[int, str]:
        """Copy device -> host. (exit code, what to report)."""
        raise NotImplementedError

    async def describe(self) -> None:
        """Read what the device is into props, and say it in the border."""
        raise NotImplementedError

    async def load_packages(self) -> None:
        """The app list the sidebar filters, and the names behind it."""
        raise NotImplementedError

    async def stats(self) -> dict[str, str]:
        """batt, load, mem, ip, frida and pid, as the stats line wants them."""
        raise NotImplementedError

    async def package_chosen(self) -> None:
        """Anything this family has to look up once when the app changes."""

    async def system_info(self) -> None:
        """Dump what the device is into the log."""
        raise NotImplementedError

    def dump_sections(self, s: dict[str, list[str]], width: int) -> None:
        """A row per section of a batched dump, with frida-server's pid folded in.

        Whether frida-server is up belongs in a summary of what the device is,
        and it is the pid that belongs there — not the process table it was
        read out of, which is three hundred lines on a phone.

        A row is what the device has, not what it was asked for: the shell's
        word for a command or a path that is not there — magisk on a phone
        without it — is a dash. See not_there(). Everything here is
        device-supplied, so it is escaped, not trusted.
        """
        pid = self.frida_in(s.pop("ps", []))
        s["frida"] = [f"pid {pid}" if pid else "not running"]
        for key, lines in s.items():
            body = " · ".join(ln.strip() for ln in lines if ln.strip() and not not_there(ln))
            pad = " " * max(0, width - len(key))
            self.write(f"  [b]{escape(key)}{pad}[/] {escape(body) or '-'}")

    async def install(self, path: str) -> tuple[int, str]:
        """Install an app package off the host. (exit code, what to report)."""
        raise NotImplementedError

    async def existing_exports(self, dest: str, *, pkg: str | None = None) -> list[Path]:
        """Paths of any exported files that already exist in dest."""
        return []

    async def save_app(self, dest: str, *, pkg: str | None = None) -> None:
        """Save the selected app's package into a host directory."""
        raise NotImplementedError

    async def shell_argv(self) -> tuple[list[str], str]:
        """(argv, label) for an interactive shell on the device."""
        raise NotImplementedError

    async def set_login(self) -> None:
        """Ask for whatever credentials this family needs, if it needs any."""
        self.write(f"[dim]{self.kind} needs no login: it is reached over the device's"
                   " own debug interface")

    def mirror_argv(self, index: int) -> list[str]:
        """The mirroring window for this device, as the index-th one open."""
        raise NotImplementedError

    async def mirror_ready(self) -> tuple[bool, str]:
        """Whether the device meets prerequisites to start screen mirroring."""
        return True, ""

    async def log_command(self, pid: str) -> list[str]:
        """The device log: the whole device, or narrowed to one pid.

        A pid and not a package: it is the only thing both families can
        actually narrow by, and an app that is not running has none — so the
        caller decides whether there is a filter to be had and this is only
        asked how to apply it. See MOABile.action_log.
        """
        raise NotImplementedError

    async def app_pid(self) -> str | None:
        """The selected app's pid, if it is running at all."""
        raise NotImplementedError

    async def launch_app(self) -> bool:
        """Start the selected app, for the tools that can only attach.

        False where this device cannot start it at all — no launcher activity,
        no open(1) on the phone — which is not the same as an app that is on
        its way up, and is the difference between saying so now and waiting
        ten seconds first.
        """
        raise NotImplementedError

    async def wake_app(self) -> None:
        """Make the running app attachable, for the tools that only attach.

        Nothing to do here: on a family that leaves a process running off
        screen, a pid in the process table is a pid frida can hold.
        """

    async def data_dir(self) -> str:
        """Where the selected app keeps what it writes, or "" if not found."""
        return ""

    def server_arch(self) -> str | None:
        """The frida release architecture for this device, or None if unknown."""
        raise NotImplementedError

    def kill_frida(self, pid: str) -> str:
        """A device command that stops frida-server.

        kill, not pkill: a jailbroken phone has Darwin's ps but not always
        procps, and pkill is the half that is usually missing — and the pid is
        already in hand either way.
        """
        return f"kill -9 {pid}"

    @property
    def cpu(self) -> str:
        """What the device says its processor is, for a frida build to match."""
        return "?"

    def summary(self) -> str:
        """A few words naming the device, for the sidebar row."""
        return ""

    async def frida_blocker(self) -> str | None:
        """Why frida-server cannot run on this device, or None when it can."""
        return None

    async def check_art_module(self) -> bool:
        """Check for Google Play ART update (com.google.android.art), which breaks frida."""
        return True

    async def clear_app_data(self, *, pkg: str | None = None) -> bool:
        """Clear all data for the selected app without uninstalling it."""
        raise NotImplementedError

    async def _local_frida_version(self) -> tuple[str | None, str]:
        rc, out = await sh("frida", "--version")
        if rc != 0:
            return None, out
        m = re.search(r"\d+(?:\.\d+)+", out)
        return (m.group() if m else None), out

    async def _resolve_client_cmd(
        self, tool: str, bin_fn: Callable[[str], Path], *, need_objection: bool = False,
    ) -> str:
        if not (ver := self.frida_version):
            return tool
        vdir = client_venv_dir(ver)
        ready = (vdir / ".ready").is_file()
        bin_path = bin_fn(ver)
        if ready and bin_path.exists():
            return str(bin_path)
        local_ver, _ = await self._local_frida_version()
        if local_ver == ver and (not need_objection or shutil.which(tool)):
            return tool
        had_ready = client_venv_ready(ver)
        installed = await ensure_client_venv(ver, self.write)
        if installed and bin_path.exists():
            return str(bin_path)
        if need_objection and had_ready:
            obj_bin = await ensure_client_objection(ver, self.write)
            if obj_bin and obj_bin.exists():
                return str(obj_bin)
        return tool

    async def get_frida_cmd(self) -> str:
        """Resolve the frida client executable to run for this panel."""
        return await self._resolve_client_cmd("frida", client_frida_bin)

    async def get_objection_cmd(self) -> str:
        """Resolve the objection client executable to run for this panel."""
        return await self._resolve_client_cmd(
            "objection", client_objection_bin, need_objection=True,
        )

    # -------------------------------------------------------------- lifecycle

    async def load(self) -> None:
        await self.describe()
        await self.load_packages()
        await self.refresh_stats()

    async def refresh_stats(self) -> None:
        # is_attached, not is_mounted: see TerminalPane._spawn.
        if not self.is_attached:         # unplugged while a poll was in flight
            return
        now = await self.stats()
        if not self.is_attached:         # closed or unplugged while this was in flight
            return
        if not self._mirror_starting and self.mirror and self.mirror.poll() is not None:
            self.mirror = None
            self._mirror_drainer = None
        # ● and ○, the marks the device list already uses, with the pid beside
        # the ones that have one: "on pid 9001" three times over did not fit a
        # panel with another panel beside it.
        frida = f"[$success]●[/] {now['frida']}" if now.get("frida") else "[dim]○[/]"
        mirror = f"[$success]●[/] {self.mirror.pid}" if self.mirror else "[dim]○[/]"
        logs = "[$success]●[/]" if self.log_stream in self.streams else "[dim]○[/]"
        batt = f"{level}%" if (level := now.get("batt", "?")) != "?" else "?"
        # Suppressed as one block: the panel can be torn down between the check
        # above and here, and its children go first — so every child lookup in
        # this section has to be inside it.
        with contextlib.suppress(NoMatches):
            self.query_one(f"#stats-{self.uid}", Static).update(
                f"[dim]app  [/] [b]{escape(self.package or '-')}[/]"
                f"  [dim]pid[/] [b]{now.get('pid') or '-'}[/]\n"
                # No stray % on a battery nobody could read: "?%" reads as
                # a number that came back wrong rather than as one that never
                # came back.
                f"[dim]batt [/] {batt}   "
                f"[dim]load[/] {now.get('load') or '?'}   [dim]mem[/] {now.get('mem') or '?'}\n"
                # Escaped: the address can be the host this panel was
                # pointed at, which is whatever was typed at u, and
                # Static.update() has no fallback for markup it cannot parse.
                f"[dim]ip   [/] {escape(now.get('ip') or '?')}\n"
                f"[dim]frida[/] {frida}   [dim]{self.mirror_tool}[/] {mirror}"
                f"   [dim]{self.log_stream}[/] {logs}"
            )

    async def shutdown(self) -> None:
        """Kill everything this panel started; nothing outlives the TUI."""
        self._shutting_down = True
        reap_procs: list[subprocess.Popen[Any]] = []
        with contextlib.suppress(NoMatches):     # already partly torn down
            for pane in list(self.panes):
                if (
                    isinstance(pane, TerminalPane)
                    and (proc := pane.proc) is not None
                    and proc.poll() is None
                ):
                    reap_procs.append(proc)
                    pane.proc = None
                pane.stop(sync=False)
        if self.mirror:
            proc, self.mirror = self.mirror, None
            reap_procs.append(proc)
        for name in list(self.streams):
            self.stop_stream(name)          # the same whole-group kill as a toggle
        if reap_procs:
            await asyncio.gather(*(asyncio.to_thread(_reap_force, p) for p in reap_procs))

    async def on_unmount(self) -> None:
        if not self._shutting_down:
            await self.shutdown()

    # ------------------------------------------------------------ frida-server

    def frida_in(self, lines: list[str]) -> str | None:
        """frida-server's pid out of what frida_ps printed, or None.

        The first field of a line and nothing else. Any digit anywhere used to
        do, and then a shell that could not find `ps` answered `sh: 1: ps: not
        found` — and frida was reported as running on pid 1.
        """
        return next((m.group(1) for line in lines
                     if (m := re.match(self.frida_re, line))), None)

    async def frida_pid(self) -> str | None:
        """The pid of frida-server on the device, or None if it is not running."""
        _, out = await self.run(self.frida_ps, root=False)
        return self.frida_in(out.splitlines())

    async def toggle_frida(self) -> None:
        """Start frida-server, or stop it if it is already up."""
        async with self._frida_lock:
            if not self.still_attached:
                return
            if not (pid := await self.frida_pid()):
                await self._ensure_frida_locked()
                return
            if not self.still_attached:
                return
            self.write(f"kill    {self.server_path} (pid {pid})")
            rc, out = await self.run(self.kill_frida(pid))
            if rc != 0 and out.strip():
                self.write(f"[red]{escape(out.strip())}")
            await asyncio.sleep(0.5)
            still = await self.frida_pid()
            if not self.still_attached:
                return
            if still:
                self.fail(f"frida-server is still running, pid {still}")
            else:
                self.write("[dim]frida-server stopped")
            await self.refresh_stats()

    def junk_files(self) -> str:
        """Every path a frida-server install of ours may have left behind."""
        extra_junk = f"{self.jb}/usr/lib/frida-1.0" if hasattr(self, "jb") else ""
        return " ".join(dict.fromkeys(
            filter(None, (self.server_path, self._detected_server_path,
                          self.server_junk, extra_junk))
        ))

    async def do_purge(self, verbose: bool = True, log_prefix: str = "removed") -> bool:
        """Stop frida-server and delete it, so the device keeps nothing of ours."""
        junk = self.junk_files()
        if pid := await self.frida_pid():
            if verbose:
                self.write(f"kill    {self.server_path} (pid {pid})")
            await self.run(self.kill_frida(pid))
            await asyncio.sleep(0.5)
        rc, out = await self.run(f"rm -rf {junk}")
        log_path = (f"{self.staging_dir}/frida-server.log"
                    if self.staging_dir else f"{self.server_path}.log")
        await self.run(f"rm -f {shlex.quote(log_path)}")
        if rc != 0:
            if verbose:
                self.fail(out.strip() or f"rm exited {rc}")
            return False
        self._detected_server_path = None
        self.frida_version = None
        if verbose:
            self.write(f"[dim]{log_prefix} {junk}")
        await self.refresh_stats()
        return True

    async def purge_frida(self) -> None:
        """Stop frida-server and delete it, so the device keeps nothing of ours.

        Stopping it leaves tens of megabytes at a path anyone looking for it
        would recognise. Putting it back costs one push from the cache, so
        leaving nothing behind is cheap enough to be worth a key of its own.
        """
        junk = self.junk_files()
        choice = await self.mob.push_screen_wait(ConfirmScreen(
            f"take frida-server off {self.serial}",
            f"stop it and delete {junk}",
            "leave it on the device",
            extra=("a", "purge device frida AND all local client environments"),
        ))
        if not choice or not self.still_attached:
            return
        async with self._frida_lock:
            if not self.still_attached:
                return
            purged = await self.do_purge(verbose=True, log_prefix="removed")
        if choice == "a":
            def _live_extras() -> set[str]:
                return self._active_frida_versions(
                    "", getattr(self.mob, "panels", ()), None if purged else self,
                )

            cleaned = await purge_all_client_venvs(_live_extras)
            await self.prune_cache("", _live_extras)
            self.write(f"[dim]removed {cleaned} local frida client environment(s)")

    async def _choose_frida_version(self, ver: str, arch: str) -> tuple[bool, str] | None:
        """Ask whether to install/replace frida-server or start existing / custom build."""
        there = await self.server_bytes()
        if not self.still_attached:
            return None
        if there is not None:
            self.write(f"found   [b]{self.server_path}[/] already on the device"
                       f" ({there // 1024} KiB)")
            choice = await self.mob.push_screen_wait(ConfirmScreen(
                f"{self.server_path} is already on {self.serial} ({there // 1024} KiB)",
                f"replace it with the build matching frida {ver} ({arch})",
                "start the one that is already there",
                extra=("c", "download and install a specific frida version"),
            ))
            if not self.still_attached:
                return None
            if not choice:
                return False, ver
        else:
            choice = await self.mob.push_screen_wait(ConfirmScreen(
                f"frida-server is not on {self.serial}",
                f"download and install client version frida {ver} ({arch})",
                "cancel",
                extra=("c", "download and install a specific frida version"),
            ))
            if not choice or not self.still_attached:
                return None
        if choice == "c":
            chosen = await self.mob.push_screen_wait(AskScreen(
                "install specific frida version", "", "e.g. 16.7.19 or 15.2.2",
                history=getattr(self.mob, "frida_version_history", None),
            ))
            if not self.still_attached or not chosen or not chosen.strip():
                return None
            ver = chosen.strip().lstrip("vV")
            if not re.fullmatch(r"\d+(?:\.\d+)+(?:-[0-9A-Za-z.]+)?", ver):
                self.fail(f"invalid frida version: {chosen.strip()!r}")
                return None
            self.write(f"custom  [b]frida {escape(ver)}[/] · device [b]{escape(self.cpu)}[/]"
                       f" -> server [b]{self.frida_platform}-{arch}[/]")
        return True, ver

    async def ensure_frida(self) -> bool:
        """Make sure frida-server is running, installing it if needed. Verbose."""
        async with self._frida_lock:
            return await self._ensure_frida_locked()

    async def _ensure_frida_locked(self) -> bool:
        pid = await self.frida_pid()
        if not self.still_attached:
            return False
        if not pid:
            blocker = await self.frida_blocker()
            if not self.still_attached:
                return False
            if blocker:
                self.fail(blocker)
                return False
        if not await self.check_art_module():
            return False
        if pid:
            self.write(f"frida-server already running, pid {pid} ({self.server_path})")
            await self.warn_drift()
            return True
        # The server must match the local client version exactly or attach fails.
        ver, out = await self._local_frida_version()
        if not self.still_attached:
            return False
        if ver is None:
            self.fail(f"frida did not report a version: {out.strip()[:80] or 'no output'}")
            return False
        arch = self.server_arch()
        if arch is None:
            # Guessing here installs a binary the device cannot execute, and the
            # failure shows up later as an unexplained "did not stay up".
            self.fail(f"no frida-server build for {self.kind} cpu {self.cpu!r}")
            return False
        self.write(f"client  [b]frida {ver}[/] · device [b]{escape(self.cpu)}[/]"
                   f" -> server [b]{self.frida_platform}-{arch}[/]")
        picked = await self._choose_frida_version(ver, arch)
        if picked is None:
            return False
        should_install, ver = picked
        if not should_install:
            ok = await self.launch_server("the frida-server already on the device")
            if ok:
                await self.warn_drift()
            return ok
        _ACTIVE_FRIDA_VERSIONS[ver] = _ACTIVE_FRIDA_VERSIONS.get(ver, 0) + 1
        try:
            if (payload := await self.server_files(ver, arch)) is None:
                return False
            if not self.still_attached:
                return False
            await self.do_purge(verbose=True, log_prefix="purge  ")
            for local, remote in payload:
                try:
                    size_kib = local.stat().st_size // 1024
                except OSError as exc:
                    self.fail(f"push failed: {exc.strerror or exc}")
                    await self.do_purge(verbose=False)
                    return False
                self.write(f"push    [b]{escape(local.name)}[/] -> [b]{escape(remote)}[/]"
                           f"  [dim]({size_kib} KiB)[/]")
                rc, out = await self.push(str(local), remote)
                if rc != 0:
                    self.fail(f"push failed: {out.strip()}")
                    # do not leave a server with no agent beside it, or vice versa
                    await self.do_purge(verbose=False)
                    return False
                await self.run(f"chmod 755 {shlex.quote(remote)}")
            if not self.still_attached:
                return False
            self._detected_server_path = None
            ok = await self.launch_server(f"frida-server {ver} ({arch})")
            if ok:
                self.frida_version = ver
            return ok
        finally:
            if (left := _ACTIVE_FRIDA_VERSIONS.get(ver, 0) - 1) > 0:
                _ACTIVE_FRIDA_VERSIONS[ver] = left
            else:
                _ACTIVE_FRIDA_VERSIONS.pop(ver, None)

    def _server_version_candidates(self) -> list[str]:
        return [self._detected_server_path or self.server_path]

    async def warn_drift(self) -> None:
        """Say so when the server on the device is not the client's version.

        The two have to match exactly, and the error frida prints when they do
        not names neither number — so a mismatch reads as a broken device
        rather than as the one-line fix it is.
        """
        here_ver, _ = await self._local_frida_version()
        there = None
        for srv in self._server_version_candidates():
            rc, out = await self.run(f"{shlex.quote(srv)} --version")
            if rc == 0 and (m := re.search(r"\d+(?:\.\d+)+", out)):
                there = m
                if self._detected_server_path is None and srv != self.server_path:
                    self._detected_server_path = srv
                break
        if there:
            self.frida_version = there.group()
        if here_ver and there and here_ver != there.group():
            ver = there.group()
            if client_venv_ready(ver):
                self.write(f"[dim]frida-server {ver} on the device"
                           f" — using isolated client {ver} (system is {here_ver})[/]")
            else:
                self.write(f"[yellow]frida-server {ver} on the device"
                           f" (system is {here_ver}) — isolated client {ver} will be used[/]")

    async def server_files(self, ver: str, arch: str) -> list[tuple[Path, str]] | None:
        """(local file, where it goes on the device) for everything frida needs."""
        raise NotImplementedError

    @staticmethod
    def _active_frida_versions(
        exclude_ver: str = "",
        panels: Iterable[DevicePanel] = (),
        self_panel: DevicePanel | None = None,
    ) -> set[str]:
        active = {
            v for v, count in _ACTIVE_FRIDA_VERSIONS.items()
            if count > 0 and v != exclude_ver
        }
        active |= {
            p.frida_version for p in panels
            if p is not self_panel and p.frida_version and p.frida_version != exclude_ver
        }
        return active

    async def _fetch_arch_file(
        self,
        ver: str,
        archs: list[str],
        name_for: Callable[[str], str],
        url_for: Callable[[str], str],
        *,
        pipe: str = "",
        extra_cached: Callable[[str], Path | None] | None = None,
    ) -> tuple[str, Path] | None:
        """Pick cached or download frida archive/binary across arch fallbacks."""
        await self.prune_cache(
            ver,
            lambda: self._active_frida_versions(ver, getattr(self.mob, "panels", ()), self),
        )
        for a in archs:
            if extra_cached and (hit := extra_cached(a)) is not None:
                return a, hit
            local = CACHE / name_for(a)
            try:
                size = local.stat().st_size if local.exists() else 0
            except OSError:
                size = 0
            if size >= MIN_SERVER_BYTES:
                self.write(f"cached  [b]{escape(str(local))}[/] ({size // 1024} KiB)")
                return a, local
            is_last = (a == archs[-1])
            self._last_download_err = None
            if await self.download(url_for(a), local, pipe=pipe, quiet=not is_last):
                return a, local
            if not is_last:
                if self._last_download_err == "error":
                    return None
                self.write(f"[dim]{self.frida_platform}-{a} not found, "
                           f"trying fallback {self.frida_platform}-{archs[-1]}...[/]")
        return None

    @staticmethod
    async def prune_cache(
        ver: str,
        keep_extra: Iterable[str] | Callable[[], Iterable[str]] = (),
    ) -> None:
        """Keep one version's worth. The server has to match the local client
        exactly, so a build for a frida that has since been upgraded past will
        never be pushed again — and each one is tens of megabytes.

        Nowhere to cache is not fatal: XDG_CACHE_HOME or HOME can be somewhere
        this cannot write, and the fetch that follows says so in one line. An
        OSError out of here is a worker exception, which takes the whole app
        and every panel's record of the work with it.
        """
        try:
            CACHE.mkdir(parents=True, exist_ok=True)
            entries = list(CACHE.iterdir())
        except OSError:
            return
        static_keep: set[str] | None = (
            None if callable(keep_extra) else {v for v in keep_extra if v}
        )

        def _compute_keep() -> set[str]:
            keep = ({ver} if ver else set()) | (
                {v for v in keep_extra() if v}
                if callable(keep_extra) else (static_keep or set())
            )
            keep |= {v for v, count in _ACTIVE_FRIDA_VERSIONS.items() if count > 0}
            if CLIENTS_CACHE.exists():
                with contextlib.suppress(OSError):
                    keep |= {
                        d.name.removeprefix("frida-")
                        for d in CLIENTS_CACHE.iterdir()
                        if d.is_dir() and not d.is_symlink() and d.name.startswith("frida-")
                    }
            return keep

        def _matches(name: str, keep: set[str]) -> bool:
            return any(f"-{v}-" in name or f"_{v}_" in name for v in keep)

        keep = _compute_keep()
        for stale in entries:
            if (
                stale.name == "clients"
                or stale.name.startswith(".")
                or _matches(stale.name, keep)
            ):
                continue
            if (existing := _DOWNLOAD_LOCKS.get(stale)) is not None and existing.locked():
                continue
            lock = _DOWNLOAD_LOCKS.setdefault(stale, asyncio.Lock())
            async with lock:
                keep = _compute_keep()
                if _matches(stale.name, keep):
                    continue
                try:
                    if stale.is_dir() and not stale.is_symlink():
                        await asyncio.to_thread(shutil.rmtree, stale, ignore_errors=True)
                    else:
                        await asyncio.to_thread(stale.unlink, missing_ok=True)
                except OSError:
                    continue
                keep = _compute_keep()

    async def download(self, url: str, into: Path, pipe: str = "", quiet: bool = False) -> bool:
        """Fetch url into a file, optionally through a decompressor.

        Anything short is a cut connection or an error page, never a build:
        pushing one of those fails on the device with nothing that says why.
        """
        lock = _DOWNLOAD_LOCKS.setdefault(into, asyncio.Lock())
        async with lock:
            self._last_download_err = None
            with contextlib.suppress(OSError):
                if into.exists() and into.stat().st_size >= MIN_SERVER_BYTES:
                    return True
            self.write(f"fetch   {escape(url)}")
            part: Path | None = None
            try:
                into.parent.mkdir(parents=True, exist_ok=True)
                fd, tmp_name = tempfile.mkstemp(
                    prefix=f".{into.name}.", suffix=".part", dir=into.parent,
                )
                os.close(fd)
                part = Path(tmp_name)
                cmd_str = (
                    f"curl -fsSL --proto '=https' --proto-redir '=https' "
                    f"{shlex.quote(url)}{pipe} > {shlex.quote(str(part))}"
                )
                rc, out = await sh("sh", "-c", cmd_str, timeout=600)
                if rc != 0 or not part.exists() or part.stat().st_size < MIN_SERVER_BYTES:
                    size = part.stat().st_size if part.exists() else 0
                    is_404 = rc != 0 and "404" in out
                    self._last_download_err = "404" if is_404 else "error"
                    if not quiet or not is_404:
                        self.fail(f"download failed ({size} bytes): {out.strip()[:200]}")
                    return False
                part.replace(into)
                self.write(f"fetched {into.stat().st_size // 1024} KiB")
                return True
            except OSError as exc:
                self._last_download_err = "error"
                self.fail(f"cache error for {into}: {exc.strerror or exc}")
                return False
            finally:
                if part is not None:
                    with contextlib.suppress(OSError):
                        part.unlink(missing_ok=True)

    async def server_bytes(self) -> int | None:
        """Size of the frida-server already on the device, or None if there is none.

        wc, not `ls -l`: its output is one number on every toybox, busybox and
        Darwin build, where the columns of ls are not.
        """
        srv_q = shlex.quote(self.server_path)
        rc, out = await self.run(f"[ -f {srv_q} ] && wc -c < {srv_q}")
        if rc != 0:
            return None
        return next((int(tok) for tok in out.split() if tok.isascii() and tok.isdigit()), None)

    async def launch_server(self, what: str) -> bool:
        """chmod and start whatever is at server_path, then confirm it stayed up."""
        path = self._detected_server_path or self.server_path
        path_q = shlex.quote(path)
        log_path = f"{self.staging_dir}/frida-server.log" if self.staging_dir else f"{path}.log"
        if old_pid := await self.frida_pid():
            await self.run(self.kill_frida(old_pid))
            await asyncio.sleep(0.3)
        self.write(f"chmod   755 {escape(path)}")
        await self.run(f"chmod 755 {path_q}")
        await self.run(f"rm -f {shlex.quote(log_path)}")
        self.write(f"exec    nohup {escape(path)} &   [dim](as root)[/]")
        # </dev/null as well as the redirected output: over ssh the channel
        # stays open while anything still holds stdin, and the call that
        # started the server would never return.
        await self.run(f"nohup {path_q} >{shlex.quote(log_path)} 2>&1 </dev/null &")
        pid = None
        for _ in range(6):
            await asyncio.sleep(0.5)
            if not self.still_attached:
                return False
            pid = await self.frida_pid()
            if not self.still_attached:
                return False
            if pid:
                break
        if pid:
            self.write(f"[green]{escape(what)} is up, pid {pid}[/]")
        else:
            _, err = await self.run(f"cat {shlex.quote(log_path)} 2>/dev/null")
            if not self.still_attached:
                return False
            clean_err = " · ".join(ln.strip() for ln in err.strip().splitlines() if ln.strip())
            if len(clean_err) > 120:
                clean_err = clean_err[:117] + "…"
            if clean_err:
                self.fail(f"frida-server did not stay up: {clean_err}")
            else:
                self.fail("frida-server did not stay up — check root and the architecture")
        await self.refresh_stats()
        return pid is not None

    # ----------------------------------------------------------------- output

    def stop_stream(self, name: str) -> bool:
        """Stop a running stream. True if there was one."""
        proc = self.streams.pop(name, None)
        if proc is not None:
            # The whole group: killing adb alone leaves whatever it spawned
            # holding the pipe open, so the reader never sees EOF and the
            # stream never reports that it ended.
            safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
            with contextlib.suppress(ProcessLookupError):
                proc.kill()
        pane = self.stream_panes.pop(name, None)
        if pane is not None and pane.running:
            pane.stop()
        return proc is not None

    def start_stream(
        self, name: str, *cmd: str, keep: str = "", label: str = "",
    ) -> None:
        """Run a long-running command whose output lands in a tabbed log pane.

        `keep` drops every line that does not contain it, for a stream the tool
        itself cannot narrow: idevicesyslog filters by process name and by
        nothing else, and the pid is the precise question. See
        IosPanel.log_command.
        """
        if self._shutting_down or not self.is_attached:       # unplugged while the question was up
            return
        if name not in self.streams and name not in self.starting:
            old = self.stream_panes.pop(name, None)
            if old is not None and old.running:
                old.stop()
            self.starting.add(name)
            self._stream(name, cmd, keep, label or name)

    @work
    async def _stream(
        self, name: str, cmd: tuple[str, ...], keep: str = "", label: str = "",
    ) -> None:
        # A filter that keeps nothing looks exactly like a device with nothing
        self.said_ok(f"{name}-quiet")     # a stream restarted is news again
        try:
            proc = await asyncio.create_subprocess_exec(
                *cmd, stdin=asyncio.subprocess.DEVNULL,
                stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT,
                start_new_session=True,          # its own group, so it can be killed whole
            )
        except OSError as exc:                   # missing, not executable, no fork
            self.fail(f"{cmd[0]}: {exc.strerror or exc}")
            return
        finally:
            self.starting.discard(name)
        tabs = None
        if not self._shutting_down and self.is_attached:
            with contextlib.suppress(NoMatches):
                tabs = self.query_one(f"#tabs-{self.uid}")
        if tabs is None:
            safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
            with contextlib.suppress(ProcessLookupError, OSError):
                await proc.wait()
            return
        self.streams[name] = proc
        self._pane_seq += 1
        pane = StreamPane(
            self, name, label or name, filter_text=self.log_filter,
            pane_id=f"stream-{self.uid}-{self._pane_seq}",
        )
        self.stream_panes[name] = pane
        self.mount(pane, before=tabs)
        self._pane_started(pane)
        self.write(f"[dim]$ {escape(shlex.join(cmd))}")
        assert proc.stdout
        buffer: list[str] = []

        def flush_pane() -> None:
            if buffer:
                lines, buffer[:] = list(buffer), []
                pane.append_lines(lines)

        timer = self.set_interval(0.1, flush_pane)
        # the stats line says what is running, without blocking output drain
        stats_task = asyncio.create_task(self.refresh_stats())
        try:
            await self._drain_stream_output(proc.stdout, name, keep, buffer)
        finally:
            stats_task.cancel()
            with contextlib.suppress(asyncio.CancelledError, Exception):
                await stats_task
            timer.stop()
            flush_pane()
            if proc.returncode is None:
                with contextlib.suppress(asyncio.TimeoutError, TimeoutError):
                    await asyncio.wait_for(proc.wait(), 0.2)
            if proc.returncode is None:
                safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
                with contextlib.suppress(ProcessLookupError, OSError):
                    await proc.wait()
            if self.streams.get(name) is proc:
                del self.streams[name]
            if self.stream_panes.get(name) is pane and pane.running:
                pane.mark_ended(proc.returncode or 0)
        self.write(f"[dim]{name} ended")
        if self.is_attached:
            await self.refresh_stats()

    async def _drain_stream_output(
        self,
        stream: asyncio.StreamReader,
        name: str,
        keep: str,
        buffer: list[str],
    ) -> None:
        seen = kept = 0

        def wanted(line: str) -> bool:
            nonlocal kept
            if keep and keep not in line:
                return False
            kept += 1
            return True

        tail = b""
        while chunk := await stream.read(65536):
            *lines, tail = (tail + chunk).split(b"\n")
            for raw in lines:
                seen += 1
                if wanted(line := raw.decode(errors="replace").rstrip()):
                    buffer.append(line)
            if keep and not kept and seen > 300:
                self.say_once(
                    f"{name}-quiet",
                    f"{seen} lines and none from {keep}: what the app logs"
                    " may not reach this stream at all — l twice for"
                    " everything on the device",
                    quiet=True,
                )
            if len(tail) > MAX_LINE_BYTES:
                if wanted(cut := tail.decode(errors="replace")):
                    buffer.append(cut)
                tail = b""
            if len(buffer) > 500:
                del buffer[:-500]
        if tail and wanted(last := tail.decode(errors="replace").rstrip()):
            buffer.append(last)


class AndroidPanel(DevicePanel):
    """An Android device over adb, with root through su where it has it."""

    kind = "android"
    installs = ".apk"
    home_dir = "/sdcard"
    # The one directory adb can write to with no root, which is where a push
    # aimed somewhere it cannot write is landed before su moves it.
    staging_dir = ANDROID_TMP
    server_path = ANDROID_SERVER
    # frida-server opens its control socket in a directory of its own next to
    # the binary, and removing the binary alone leaves that behind.
    server_junk = ANDROID_FRIDA_SOCKET
    frida_platform = "android"
    frida_ps = ANDROID_FRIDA_PS
    mirror_tool = "scrcpy"
    log_stream = "logcat"

    async def adb(self, *args: str, timeout: float = 15) -> tuple[int, str]:
        return await sh("adb", "-s", self.serial, *args, timeout=timeout)

    async def su(self, script: str, timeout: float = 15) -> tuple[int, str]:
        """Run a script as root, whole.

        Quoted as one word: adb joins the arguments it is given and the shell
        on the device parses the lot again, so an unquoted script left its
        pipes, redirects and `&&` to that outer shell — only the first command
        of it ran as root — and `rm -f 'my file'` reached su as three
        arguments, which is a delete of the wrong files.
        """
        return await self.adb("shell", "su", "-c", shlex.quote(script), timeout=timeout)

    async def run(self, script: str, timeout: float = 15, root: bool = True) -> tuple[int, str]:
        """Through su where there is root, so /data/data is reachable at all."""
        return await (self.su(script, timeout) if self.root and root
                      else self.adb("shell", script, timeout=timeout))

    async def copy_in(self, local: str, remote: str) -> tuple[int, str]:
        l_safe, r_safe = DeviceList._safe_path(local), DeviceList._safe_path(remote)
        self.write(f"[dim]$ adb push {escape(shlex.join([l_safe, r_safe]))}")
        rc, out = await self.adb("push", l_safe, r_safe, timeout=600)
        return rc, out.strip() or ("adb push failed" if rc else f"{local} -> {remote}")

    @property
    def can_stage(self) -> bool:
        # adb push is not root even where the shell is, exactly as adb pull is
        # not — and /data/data, where the browser's a key goes, is behind su.
        return self.root

    async def pull(self, remote: str, local: str) -> tuple[int, str]:
        r_safe, l_safe = DeviceList._safe_path(remote), DeviceList._safe_path(local)
        self.write(f"[dim]$ adb pull {escape(shlex.join([r_safe, l_safe]))}")
        rc, out = await self.adb("pull", r_safe, l_safe, timeout=600)
        # adb pull is not root even where the shell is, so a file it refuses is
        # read back through su instead. Directories are left to adb.
        if rc != 0 and self.root and not remote.endswith("/"):
            return await self.cat_out(remote, local)
        return rc, out.strip() or ("adb pull failed" if rc else f"{remote} -> {local}")

    @staticmethod
    def _strip_cat_marker(part: Path, marker_b: bytes) -> tuple[bool, int]:
        raw_size = part.stat().st_size
        if raw_size < len(marker_b):
            return False, 0
        with part.open("rb+") as check:
            check.seek(raw_size - len(marker_b))
            if check.read(len(marker_b)) != marker_b:
                return False, 0
            size = raw_size - len(marker_b)
            check.truncate(size)
            return True, size

    async def cat_out(self, target: str, local: str) -> tuple[int, str]:
        """Read a root-only file out through su, since adb pull is not root."""
        base = target.rsplit("/", 1)[-1]
        if base in ("", ".", ".."):
            return 1, "invalid path"
        target_q = shlex.quote(target)
        rc, out = await self.su(f"[ -f {target_q} ] && [ -r {target_q} ]")
        if rc != 0:
            return 1, out.strip() or f"{target}: unreadable even as root"
        dest = Path(local)
        dest = dest / base if dest.is_dir() else dest
        marker = f"__MOABILE_OK_{secrets.token_hex(8)}__"
        marker_b = marker.encode()
        part: Path | None = None
        err = b""
        size = 0
        try:
            fd, part_name = tempfile.mkstemp(
                prefix=".moabile-pull-", suffix=".part", dir=dest.parent,
            )
            part = Path(part_name)
            with os.fdopen(fd, "wb") as sink:
                proc = await asyncio.create_subprocess_exec(
                    "adb", "-s", self.serial, "exec-out", "su", "-c",
                    shlex.quote(f"cat -- {target_q} 2>/dev/null && printf %s {marker}"),
                    stdin=asyncio.subprocess.DEVNULL, stdout=sink,
                    stderr=asyncio.subprocess.PIPE, start_new_session=True,
                )
                try:
                    _, err = await asyncio.wait_for(proc.communicate(), 600)
                except (asyncio.TimeoutError, TimeoutError):
                    safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
                    await proc.wait()
                    return 1, f"{target}: timed out after 600s"
                except BaseException:
                    safe_killpg(getattr(proc, "pid", None), signal.SIGKILL, own_group=True)
                    with contextlib.suppress(ProcessLookupError, OSError):
                        await proc.wait()
                    raise
            ok = False
            if not proc.returncode:
                ok, size = await asyncio.to_thread(self._strip_cat_marker, part, marker_b)
            if proc.returncode or not ok:
                return 1, (err.decode(errors="replace").strip()
                           or f"{target}: unreadable even as root")
            part.replace(dest)
        except OSError as exc:                 # adb gone, nowhere to write, no room
            return 1, f"{part or dest}: {exc.strerror or exc}"
        finally:
            if part is not None:
                with contextlib.suppress(OSError):
                    part.unlink(missing_ok=True)
        return 0, f"{dest} ({size} bytes, via su)"

    @property
    def cpu(self) -> str:
        return self.props.get("ro.product.cpu.abi", "?")

    def summary(self) -> str:
        return self.props.get("ro.product.model", "")

    def server_arch(self) -> str | None:
        return ABIS.get(self.cpu)

    async def server_files(self, ver: str, arch: str) -> list[tuple[Path, str]] | None:
        """One binary, published ready to run."""
        archs = [arch]
        if arch == "arm64":
            archs.append("arm")
        elif arch == "x86_64":
            archs.append("x86")
        picked = await self._fetch_arch_file(
            ver, archs,
            lambda a: f"frida-server-{ver}-{self.frida_platform}-{a}",
            lambda a: f"{FRIDA_RELEASES}/{ver}/frida-server-{ver}-{self.frida_platform}-{a}.xz",
            pipe=" | xz -d",
        )
        return [(picked[1], self.server_path)] if picked else None

    async def frida_blocker(self) -> str | None:
        return None if self.root else "frida-server needs root; without it use objection patchapk"

    async def detect_art_update(self) -> bool:
        """Detect if Google Play ART update (/data/apex/active/com.google.android.art*) exists."""
        probe = (
            "pm path com.google.android.art 2>/dev/null; "
            "ls -d /data/apex/active/com.google.android.art* 2>/dev/null; "
            "true"
        )
        rc, out = await self.adb("shell", probe)
        return rc == 0 and "/data/apex/active/com.google.android.art" in out

    async def check_art_module(self) -> bool:
        """Check for Google Play ART update (com.google.android.art), which breaks frida."""
        if getattr(self, "_art_warned", False):
            return True
        if not await self.detect_art_update():
            return True
        if not self.still_attached:
            return False
        choice = await self.mob.push_screen_wait(ConfirmScreen(
            f"ART update detected on {self.serial} (com.google.android.art)",
            "uninstall update & reboot device (fixes frida/frida#2958, #3639)",
            "continue anyway (frida may crash)",
        ))
        if not self.still_attached:
            return False
        if choice:
            self.write("uninstall com.google.android.art update...")
            rc, out = await self.adb("shell", "pm", "uninstall", "com.google.android.art")
            if (rc != 0 or "success" not in out.lower()) and self.root:
                rc, out = await self.su("pm uninstall com.google.android.art")
            if rc != 0 or "success" not in out.lower():
                self.fail(f"uninstall failed: {out.strip() or 'failed'}")
                return False
            self.write(f"uninstall result: {escape(out.strip()) or 'done'}")
            self.write("rebooting device...")
            if self.root:
                await self.su("reboot")
            else:
                await self.adb("shell", "reboot")
            return False
        self._art_warned = True
        self.write("[yellow]warning:[/] com.google.android.art is active"
                   " — frida may crash (see frida/frida#2958, #3639)")
        return True

    async def clear_app_data(self, *, pkg: str | None = None) -> bool:
        """Clear all data for the selected app without uninstalling it."""
        pkg = pkg or self.package
        if not pkg:
            return False
        self.write(f"clear   [b]{escape(pkg)}[/] (pm clear)...")
        rc, out = await self.adb("shell", "pm", "clear", shlex.quote(pkg))
        if (rc != 0 or "success" not in out.lower()) and self.root:
            rc, out = await self.su(f"pm clear {shlex.quote(pkg)}")
        if rc == 0 and "success" in out.lower():
            self.write(f"[dim]cleared app data for {escape(pkg)}")
            return True
        self.fail(f"clear data failed: {out.strip() or 'failed'}")
        return False

    async def describe(self) -> None:
        rc, out = await self.adb("shell", "getprop")
        # Only what a run that worked printed, and the same reasoning as the
        # ios side: adb folds its own errors into the output, and a device that
        # stopped answering otherwise reads as one with no properties — a panel
        # of ? with nothing saying why.
        #
        # The value is greedy to the final bracket: getprop values legitimately
        # contain "]" and a value-side character class silently dropped them.
        self.props = {} if rc else dict(re.findall(r"^\[([^\]]+)\]: \[(.*)\]$",
                                                  out.replace("\r\n", "\n"), re.MULTILINE))
        if not self.props:
            self.fail(f"{last_line(out) or 'getprop said nothing'} for {self.serial}"
                       " — the device stopped answering adb; replug it, then r")
        _, who = await self.adb("shell", "su", "-c", "id")
        self.root = "uid=0" in who
        self.has_art_module = await self.detect_art_update()
        # Escaped: these come from the device. Static.update() has no fallback
        # for bad markup, so a model name containing "[/]" would take the panel
        # down the way logcat lines once took down the log.
        model = escape(self.props.get("ro.product.model", "?"))
        release = escape(self.props.get("ro.build.version.release", "?"))
        sdk = escape(self.props.get("ro.build.version.sdk", "?"))
        # The codename is what the device calls itself in a shell prompt, so
        # the panel and the prompt name the same thing: "Mi 9T · davinci".
        code = escape(self.props.get("ro.product.device", ""))
        self.border_title = (f"{escape(short_serial(self.serial))}  {model}"
                             + (f" · {code}" if code else ""))
        self.border_subtitle = (f"android {release} · api {sdk} · "
                                + ("[$success]root[/]" if self.root else "[$error]no root[/]"))
        self.write("[green]root: yes — su works[/]" if self.root else
                   "[red]root: no — su is missing or refused, so frida-server"
                   " and /data/data are out of reach[/]")

    async def load_packages(self) -> None:
        """The apps installed on the device, which is also what an install changes.

        -3, so the system's own packages stay out of it: a few hundred rows of
        com.android.* are not what anything here is pointed at, and the ios
        side asks for the same half by leaving --all off.
        """
        rc, pkgs = await self.adb("shell", "pm", "list", "packages", "-3")
        # is_package: what comes back is a path on this machine as soon as e
        # saves the apk under it.
        if rc != 0:
            self.packages = []
        else:
            self.packages = sorted(
                name for ln in pkgs.splitlines()
                if (line := ln.strip()).startswith("package:")
                and is_package(name := line.removeprefix("package:"))
            )
        if not self.packages:
            self.write("[yellow]no apps listed — check that adb reaches the device:"
                       f" {escape(last_line(pkgs)) or 'it said nothing'}")

    async def stats(self) -> dict[str, str]:
        # One shell round trip per tick. Separate adb calls per field made the
        # interface visibly lag with two devices attached.
        batch = (
            "echo @batt; dumpsys battery | grep -i 'level:';"
            "echo @load; cat /proc/loadavg;"
            "echo @mem; grep -E 'MemTotal|MemAvailable' /proc/meminfo;"
            "echo @ip; ip route;"
            f"echo @frida; {self.frida_ps};"
        )
        if self.package:
            batch += f"echo @pid; pidof {shlex.quote(self.package)};"
        # Not the exit status: a batch exits with its last command's, and the
        # last two are allowed to fail — pgrep prints nothing and exits 1 with
        # frida-server stopped, pidof the same with the app not running — so
        # the status reported a poll that answered in full as unanswered. The
        # marker is echoed by the device only if the shell ran at all, which is
        # the question being asked here.
        _, out = await self.adb("shell", batch)
        s = sections(out)
        self.say_stats("batt" in s, out, "from adb")
        total = first(s, "mem", r"MemTotal:\s+(\d+)")
        avail = first(s, "mem", r"MemAvailable:\s+(\d+)")
        # GB with one decimal: two panels side by side leave a stats line about
        # forty columns wide, and megabytes wrapped it onto a second row.
        mem = (f"{(int(total) - int(avail)) / 1e6:.1f}/{int(total) / 1e6:.1f} GB"
               if total and avail else "?")
        return {
            "batt": first(s, "batt", r"level:\s*(\d+)") or "?",
            "load": first(s, "load", r"^([\d.]+)") or "?",
            "mem": mem,
            "ip": self.address(s),
            "frida": self.frida_in(s.get("frida", [])) or "",
            "pid": first(s, "pid", r"^\s*(\d+)\b") or "-",
        }

    def address(self, s: dict[str, list[str]]) -> str:
        """What the stats line's address row says, in three falling steps.

        The device's own answer out of `ip route`; failing that the host adb
        was pointed at, which is an address only for a device reached with
        `adb connect`; failing that `usb`, because a device on the end of a
        cable with nothing on the network has none to show — the same answer
        the ios side gives for the same reason, rather than a `?` that reads
        as a number which came back wrong. See IosPanel.address.

        `?` is kept for the reading that never happened: the marker is echoed
        by the device only if the shell ran at all.
        """
        if "ip" not in s:
            return "?"
        if mine := first(s, "ip", r"src (\d+\.\d+\.\d+\.\d+)"):
            return mine
        # `adb connect` puts the address in the serial itself; a cable does not.
        host, _, port = self.serial.rpartition(":")
        return host if host and port.isascii() and port.isdigit() else "usb"

    async def system_info(self) -> None:
        """Dump what the device is, in one shell round trip."""
        batch = (
            "echo @model; getprop ro.product.manufacturer; getprop ro.product.model;"
            "getprop ro.product.device; getprop ro.product.cpu.abilist;"
            "echo @build; getprop ro.build.fingerprint;"
            "echo @patch; getprop ro.build.version.security_patch;"
            "echo @kernel; uname -r;"
            "echo @uptime; uptime;"
            "echo @selinux; getenforce;"
            "echo @crypto; getprop ro.crypto.state; getprop ro.crypto.type;"
            "echo @debug; getprop ro.debuggable; getprop ro.secure;"
            "echo @adbtcp; getprop service.adb.tcp.port;"
            "echo @proxy; settings get global http_proxy;"
            "echo @timezone; getprop persist.sys.timezone;"
            "echo @screen; wm size; wm density;"
            "echo @storage; df -h /data;"
            "echo @net; ip -o -4 addr show scope global;"
            "echo @su; command -v su; ls -d /sbin/.magisk /data/adb/magisk;"
            f"echo @ps; {self.frida_ps};"
        )
        _, out = await self.adb("shell", batch, timeout=30)
        self.write(f"[b]system  {escape(self.serial)}[/]")
        # Eight columns: timezone is the longest key this dump has.
        self.dump_sections(sections(out), 8)
        self.write(f"  [b]{'root':<8}[/] "
                   + ("[green]yes — su works[/]" if self.root else
                      "[red]no — su is missing or refused[/]"))
        if getattr(self, "has_art_module", False):
            self.write(f"  [b]{'art':<8}[/] "
                       "[yellow]com.google.android.art detected (frida issue #2958, #3639)[/]")

    async def install(self, path: str) -> tuple[int, str]:
        p_safe = DeviceList._safe_path(path)
        self.write(f"[dim]$ adb install -r {escape(p_safe)}")
        rc, out = await self.adb("install", "-r", p_safe, timeout=600)
        # "Failure [...]" with an exit status of 0 is how most builds report a
        # refused install, so the status alone is not the answer.
        if rc == 0 and "Failure" in out:
            rc = 1
        # The one an apk repackaged by objection always hits: -r updates an
        # app, but it cannot re-sign it, and android refuses a new signature
        # over an old one. Uninstalling is the fix and it takes the app's data
        # with it, so it is said rather than done.
        if "UPDATE_INCOMPATIBLE" in out or "signatures do not match" in out:
            out += (f"\n  adb -s {self.serial} uninstall {self.package or '<package>'}"
                    "  first — that removes the app's data too")
        return rc, out.strip() or ("adb install failed" if rc else "installed")

    async def _apk_paths(self, pkg: str) -> tuple[int, str, list[str]]:
        rc, out = await self.adb("shell", "pm", "path", shlex.quote(pkg))
        paths = [
            ln.strip().removeprefix("package:")
            for ln in out.splitlines()
            if ln.strip().startswith("package:")
        ]
        return rc, out, paths

    async def existing_exports(self, dest: str, *, pkg: str | None = None) -> list[Path]:
        """Paths of any apk files that already exist in dest."""
        pkg = pkg or self.package
        if not pkg:
            return []
        _, _, paths = await self._apk_paths(pkg)
        targets = [Path(dest) / f"{pkg}-{p.rsplit('/', 1)[-1]}" for p in paths]
        return [local for local in targets if local.exists()]

    async def save_app(self, dest: str, *, pkg: str | None = None) -> None:
        """Pull the package's apk — base and every split — to the host.

        Named after the package rather than kept as base.apk: two packages
        pulled into the same directory both answer to that name.
        """
        pkg = pkg or self.package
        if not pkg:
            return
        rc, out, paths = await self._apk_paths(pkg)
        if rc != 0 or not paths:
            self.fail(out.strip()
                      or f"{pkg}: no apk listed for it — pm path said nothing")
            return
        for path in paths:
            local = Path(dest) / f"{pkg}-{path.rsplit('/', 1)[-1]}"
            rc, out = await self.pull(path, str(local))
            if rc == 0:
                self.write(escape(out))
            else:
                self.fail(out)

    async def shell_argv(self) -> tuple[list[str], str]:
        """A shell on the device, with a prompt that says where it is.

        `davinci:/data/local/tmp #` — the device's own codename, the working
        directory, and the mark that says whether this is root. `-t` forces a
        pty on the device: without one the shell is not interactive and prints
        no prompt at all, which is what made `su` look like a dead terminal.
        `ENV=` keeps mksh from sourcing /system/etc/mkshrc, which would set a
        prompt of its own over this one — and on some ROMs sets none.

        No `-i` and no `su -c`, both deliberate. A shell with a pty on stdin is
        interactive without being told, while `-i` forces it even when there is
        no terminal to be interactive on. And `su -c` runs its command in a new
        session, which leaves it without a controlling terminal: that is where
        "No controlling tty" and "won't have full job control" came from. Plain
        `su -p` keeps the session and the environment, so the prompt survives
        the switch to root; a su without `-p` falls back to its own prompt.
        """
        here = re.sub(r"[^A-Za-z0-9_.-]", "_",
                      self.props.get("ro.product.device") or self.serial)
        # Quoted rather than dropped between quotes: the codename is whatever
        # the ROM put in the prop, and an apostrophe in it closed the string.
        prompt = shlex.quote(f"{here}:$PWD {'#' if self.root else '$'} ")
        tail = "su -p -c true 2>/dev/null && exec su -p || exec su" if self.root else "exec sh"
        script = f"export ENV= PS1={prompt}; {tail}"
        # The PS1 plumbing is ours, not something the user asked for: the log
        # and the pane title say what this is, not how it is set up.
        return (["adb", "-s", self.serial, "shell", "-t", script],
                f"adb -s {self.serial} shell" + (" su" if self.root else ""))

    def mirror_argv(self, index: int) -> list[str]:
        """Tiled, so a second device's window does not land on the first."""
        return ["scrcpy", "-s", self.serial, "--window-title", self.serial,
                "--window-x", str(60 + index * 420), "--window-y", "60",
                "--window-width", "400", "--window-height", "800"]

    async def log_command(self, pid: str) -> list[str]:
        args = ["adb", "-s", self.serial, "logcat", "-v", "brief"]
        if pid:
            # logcat's own --pid, which is exact and costs nothing here: the
            # device drops every other process before the line is ever sent.
            args.append(f"--pid={pid}")
        return args

    async def app_pid(self) -> str | None:
        if not self.package:
            return None
        rc, out = await self.adb("shell", "pidof", shlex.quote(self.package))
        if rc != 0:
            return None
        return next((tok for tok in out.split() if tok.isascii() and tok.isdigit()), None)

    async def launch_app(self) -> bool:
        # monkey answers "No activities found to run" for an app whose
        # launcher activity is absent or disabled, and exits 0 either way — so
        # what it said is the only thing to read, and the sentence is the
        # difference between "would not start" and knowing why it would not.
        if not self.package:
            return False
        rc, out = await self.adb("shell", "monkey", "-p", shlex.quote(self.package),
                                 "-c", "android.intent.category.LAUNCHER", "1")
        low = out.lower()
        if rc != 0 or "no activities found" in low or "monkey aborted" in low:
            self.write(f"[yellow]{escape(last_line(out)[:120] or f'monkey exited {rc}')}")
            return False
        return True

    async def data_dir(self) -> str:
        # MASTG-TECH-0008: the internal one, which is where the databases and
        # the shared_prefs are. It is named after the package, so unlike the
        # ios side there is nothing to look up.
        return f"/data/data/{self.package}" if self.package else ""


class IosPanel(DevicePanel):
    """A jailbroken iPhone: usbmux for the device, ssh for its insides.

    libimobiledevice reaches the device without any cooperation from it, which
    is how the info dump, the syslog and installing an ipa work. A shell, the
    filesystem and frida-server all need ssh, so an iproxy tunnel is opened
    per panel — local port 2222 upwards to port 22 on the phone — and
    everything else goes down it.

    No key is ever installed on the phone: that would be a file of ours left
    on a device we are meant to leave clean. Instead one connection is
    authenticated with a password and held open as an ssh multiplexing
    master, and every command after it rides that socket without
    authenticating again — which is also what keeps a status poll every three
    seconds down to one round trip rather than a fresh handshake.
    """

    kind = "ios"
    installs = ".ipa"
    home_dir = "/var/mobile"
    # mobile's own directory: where a push sudo has to finish is landed first.
    staging_dir = home_dir
    # What frida's own releases call it, which is not what anybody else does:
    # the package is frida_<ver>_iphoneos-<arch>.deb.
    frida_platform = "iphoneos"
    frida_ps = IOS_PS
    frida_re = r"^\s*(\d+)\s+\S*frida-server"
    mirror_tool = "ioscpy"
    log_stream = "syslog"

    def __init__(self, serial: str, app: MOABile) -> None:
        super().__init__(serial, app)
        self.ssh_user: str = IOS_DEFAULT_USER
        # 127.0.0.1 means "down the tunnel"; anything else is the phone's own
        # address over the network, and then no tunnel is started at all.
        self.ssh_host: str = "127.0.0.1"
        self.ssh_port: int = 0
        self.tunnel: subprocess.Popen | None = None
        # The port the tunnel's command line was last logged for, so a tunnel
        # that flaps does not log one per poll: see tunnel_up(). Whether its
        # failure has already been reported is say_once's, under "tunnel-down".
        self._tunnel_shown = 0
        # The battery reading and how many polls it has left before it is
        # asked for again: see stats().
        self._batt, self._batt_due = "?", 0

        # The address found in this machine's arp table, and how many polls
        # it has left before it is looked up again: see wifi_address().
        self._arp, self._arp_due = "", 0
        # Whether the phone has said it has no command that names an address.
        # Kept once said: see address().
        self._no_ip_tool = False
        # Each app's executable and bundle path, as the app list gave them:
        # see load_packages(), package_chosen() and bundle_dir().
        self.executables: dict[str, str] = {}
        self.bundles: dict[str, str] = {}
        self.data_containers: dict[str, str] = {}
        # The executable the selected app runs as, and the app it was looked
        # up for — None until the first lookup: see package_chosen().
        self.proc_name = ""
        self.proc_bundle = ""
        self._proc_for: str | None = None
        # The ssh multiplexing master and the password that opened it. Kept in
        # memory for as long as the panel is open and written nowhere: a
        # password belongs on disk even less than a key belongs on the phone.
        self.master: subprocess.Popen | None = None
        # Its pty stays open for as long as it runs: closing the last handle on
        # a pty hangs up everything attached to it, which took the master down
        # the moment it had finished authenticating.
        self.master_fd: int | None = None
        self.password = IOS_DEFAULT_PASSWORD
        # One opener at a time: a status poll, a stats read and an action all
        # ask for the connection at once, and without this each would tear down
        # the master the others had just authenticated.
        self.master_lock = asyncio.Lock()
        # Whether a refused password has already been reported: like the
        # tunnel, this is asked for every three seconds and must be said once.
        self.master_said = False
        self._conn_gen = 0
        # /var/jb on a rootless jailbreak, where nothing lives where it used to.
        self.jb = ""
        self._ssh_fallback_dir: Path | None = None

    @property
    def server_path(self) -> str:            # type: ignore[override]
        return f"{self.jb}/usr/sbin/frida-server"

    @property
    def server_junk(self) -> str:            # type: ignore[override]
        # The agent directory: pushed with the server, and useless without it.
        return f"{self.jb}/usr/lib/frida"

    @property
    def cpu(self) -> str:
        return self.props.get("CPUArchitecture", "?")

    def summary(self) -> str:
        return self.props.get("DeviceName", "") or self.props.get("ProductType", "")

    def server_arch(self) -> str | None:
        return IOS_ARCHS.get(self.cpu)

    # ------------------------------------------------------------------- ssh

    @property
    def _bracketed_host(self) -> str:
        return f"[{self.ssh_host}]" if ":" in self.ssh_host else self.ssh_host

    @staticmethod
    def _verified_sock_dir(d: Path) -> Path | None:
        try:
            with contextlib.suppress(FileExistsError):
                d.mkdir(mode=0o700)
            st = d.lstat()
            if not stat.S_ISDIR(st.st_mode) or st.st_uid != os.getuid():
                return None
            if stat.S_IMODE(st.st_mode) & 0o077:
                os.chmod(d, 0o700)
                if stat.S_IMODE(d.lstat().st_mode) & 0o077:
                    return None
            return d
        except OSError:
            return None

    @staticmethod
    def _ssh_control_opt(cp: str) -> str:
        if any(ch.isspace() or ch in "%\"'\\" for ch in cp):
            escaped = cp.replace("\\", "\\\\").replace('"', '\\"').replace("%", "%%")
            return f'ControlPath="{escaped}"'
        return f"ControlPath={cp}"

    def control_path(self) -> str:
        # Per-user 0700 dir keeps other local users from squatting on the socket.
        # OpenSSH appends a 17-byte suffix; sun_path is 104B on macOS (108B Linux).
        uid = os.getuid()
        raw_base = tempfile.gettempdir()
        base = Path(raw_base)
        if (
            any(ch.isspace() or ch in "%\"'\\" for ch in raw_base)
            or len(str(base / f"moabile-{uid}" / ("0" * 16))) > 84
        ) and Path("/tmp").is_dir():
            base = Path("/tmp")
        sock_dir = self._verified_sock_dir(base / f"moabile-{uid}")
        if sock_dir is None:
            if self._ssh_fallback_dir is None:
                self._ssh_fallback_dir = Path(tempfile.mkdtemp(prefix="m-", dir=str(base)))
            sock_dir = self._ssh_fallback_dir
        digest = hashlib.blake2s(
            f"{self.ssh_user}@{self.ssh_host}:{self.ssh_port}".encode(), digest_size=8,
        ).hexdigest()
        return str(sock_dir / digest)

    def ssh_argv(self, *args: str, batch: bool = True) -> list[str]:
        """ssh to this device, over the master where there is one.

        batch=False marks the connections that may have to authenticate — the
        master, and the shell when the master could not be opened. Those are
        the ones told to skip keys entirely; everything else rides the master's
        socket, has nothing to answer, and must fail rather than sit on a
        prompt nobody is watching.
        """
        cp_opt = self._ssh_control_opt(self.control_path())
        if batch:
            opts = ["-p", str(self.ssh_port), *SSH_OPTS,
                    "-o", "ControlMaster=no", "-o", cp_opt,
                    "-o", "BatchMode=yes"]
        else:
            # ControlPersist is what backgrounds a master, and the master here is
            # a process of ours we watch: told to persist, ssh forks the moment
            # it has authenticated and the process we are holding exits — which
            # open_master could only read as a refused password. Keepalives detect
            # half-open WiFi drops so polls do not stall indefinitely.
            opts = ["-p", str(self.ssh_port), *SSH_LOUD_OPTS,
                    "-o", "ControlMaster=no",
                    "-o", cp_opt, *SSH_PASSWORD_OPTS, "-o", "ControlPersist=no",
                    "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=3"]
        return ["ssh", *opts, f"{self.ssh_user}@{self.ssh_host}", *args]

    async def master_alive(self) -> bool:
        """Whether the multiplexed connection is still there to be used."""
        rc, _ = await sh(*self.ssh_argv("-O", "check"), timeout=5)
        return rc == 0

    @staticmethod
    def is_connection_error(said: str) -> bool:
        """Whether ssh output indicates a connection failure rather than bad auth."""
        s = said.lower()
        return any(
            err in s
            for err in (
                "connection refused",
                "connection reset",
                "connection closed",
                "closed by remote host",
                "kex_exchange_identification",
                "no route to host",
                "network is unreachable",
                "timed out",
                "broken pipe",
                "not answer",
            )
        )

    def show_openssh_help(self) -> None:
        """Instructions to install and enable OpenSSH on jailbroken iOS."""
        self.write("[bold yellow]To enable SSH on jailbroken iOS:[/]")
        self.write("  1. Open Sileo, Zebra, or Cydia on the device")
        self.write("  2. Search for and install [b]'OpenSSH'[/b]")
        self.write("  3. Ensure sshd is running on port 22, then press [b]r[/] or [b]u[/]")

    async def master_up(self) -> bool:
        """Make sure one authenticated connection is open for the rest to use.

        The default password every jailbreak ships with is tried first and
        never stored; when the phone's was changed, whoever is at the keyboard
        is asked once and the answer lives in memory until the panel closes.
        """
        if not self.still_attached:
            return False
        # poll(), not `ssh -O check`: the socket exists exactly as long as the
        # process holding it does, and a fork per device command is not worth
        # asking a second time.
        if (self.master and self.master.poll() is None
                and (self.ssh_host != "127.0.0.1"
                     or (self.tunnel and self.tunnel.poll() is None))):
            return True
        if self.master_said:      # asked already and refused: do not ask every poll
            return False
        async with self.master_lock:
            if not self.still_attached:
                return False
            gen = self._conn_gen
            if not await self.tunnel_up():
                return False
            if not self.still_attached or gen != self._conn_gen:
                return False
            # Someone else may have opened it, or already been refused, while
            # this call waited its turn — recheck both before asking again.
            if self.master and self.master.poll() is None:
                return True
            if self.master_said:
                return False
            if not (said := await self.open_master(self.password)):
                if not self.still_attached or gen != self._conn_gen:
                    await self.drop_master()
                    return False
                self.master_said = False
                return True
            if not self.still_attached or gen != self._conn_gen:
                return False
            if self.is_connection_error(said):
                self.master_said = True
                self.fail(f"ssh: {said[:120]}")
                self.show_openssh_help()
                return False
            # Wrong password, or none yet: ask, once, with the field masked.
            if said.strip():
                # All of it, not the one line the summary keeps: when ssh is
                # unhappy the useful part is rarely the last thing it printed.
                self.write(f"[dim]{escape(said.strip()[:400])}[/]")
            typed = await self.mob.push_screen_wait(AskScreen(
                f"password for {self.ssh_user}@{self.ssh_host}", "",
                f"{said[:90]} — kept in memory only, never written to disk", secret=True))
            if not self.still_attached or gen != self._conn_gen:
                return False
            if not typed:
                self.master_said = True
                self.write("[yellow]no password given — [b]u[/] sets the login and asks again")
                return False
            if said := await self.open_master(typed):
                if not self.still_attached or gen != self._conn_gen:
                    return False
                self.master_said = True
                self.fail(f"ssh: {said[:120]}")
                if self.is_connection_error(said):
                    self.show_openssh_help()
                return False
            if not self.still_attached or gen != self._conn_gen:
                await self.drop_master()
                return False
            self.password, self.master_said = typed, False
            return True

    def _drain_master(self, fd: int | None = None) -> None:
        target = self.master_fd if fd is None else fd
        if target is not None and target == self.master_fd:
            try:
                if os.read(target, 65536):
                    return
            except BlockingIOError:
                return
            except OSError:
                pass
        if target is not None:
            with contextlib.suppress(RuntimeError, ValueError, OSError):
                asyncio.get_running_loop().remove_reader(target)

    async def open_master(self, password: str) -> str:
        """Open the master on a pty of its own, typing password at its prompt.

        ssh takes a password from a terminal and from nothing else, and there
        is deliberately no key to fall back on — so the one connection that
        has to authenticate gets a pty, off screen, and the password goes
        straight down it rather than onto a command line where `ps` would show
        it. Returns "" when the master is up, or what ssh said when it is not.
        """
        gen = self._conn_gen
        await self.drop_master()
        # ssh unlinks its control socket when it is asked to close and not when
        # it is killed, so a crash, a SIGKILL or an older build leaves the file
        # behind — and `-M` will not reuse one it finds: "ControlSocket ...
        # already exists, disabling multiplexing", after which the master is
        # not a master, nothing can ride it, and the panel asks for a password
        # again on every open. Ask a live one to go; unlink what is left.
        sock = Path(self.control_path())
        if sock.exists() or sock.is_symlink():
            await sh(*self.ssh_argv("-O", "exit"), timeout=5)
            sock.unlink(missing_ok=True)
        if gen != self._conn_gen or not self.still_attached:
            return "ssh cancelled"
        argv = self.ssh_argv("-M", "-N", batch=False)
        try:
            # A controlling terminal, which is where ssh insists on reading a
            # password from — see spawn_on_pty(). SSH_ASKPASS_REQUIRE because
            # a DISPLAY set on this machine would otherwise send the prompt to
            # a graphical window nobody is looking at.
            proc, primary = spawn_on_pty(
                argv, env={**os.environ, "SSH_ASKPASS_REQUIRE": "never"})
        except OSError as exc:
            return f"ssh: {exc.strerror or exc}"
        os.set_blocking(primary, False)
        said, asked, was_off, seen, sent_tick = "", 0, False, -1, -1

        def drain() -> None:
            """Read whatever ssh has said, with the password taken back out.

            Everything reported out of here — the refusal, the exit, the
            timeout — is a line of `said`, and `said` goes into the panel's
            log. The one path that answers on the prompt rather than on the
            echo going off is the path where echo may still be on, and there
            the password comes straight back as input the far end echoed. It
            is the one thing in this program that must not reach a log or an
            svg of the screen.
            """
            nonlocal said
            while True:
                try:
                    chunk = os.read(primary, 65536)
                except OSError:
                    break
                if not chunk:
                    break
                said += chunk.decode(errors="replace")
            if len(said) > 65536:
                said = said[-65536:]
            if asked and password:
                said = said.replace(password, "***")

        try:
            for tick in range(SSH_MASTER_TICKS):
                await asyncio.sleep(0.1)
                if gen != self._conn_gen:
                    return "ssh cancelled"
                drain()
                if seen < 0 and re.search(SSH_PROMPT, said, re.IGNORECASE):
                    seen = tick
                off = echo_off(primary)
                reprompt = (
                    asked > 0
                    and 0 <= seen <= tick - 10
                    and (
                        seen > sent_tick + 2
                        or bool(re.search(
                            r"denied|again|incorrect|invalid|failed", said, re.IGNORECASE,
                        ))
                    )
                )
                if (off and not was_off) or (0 <= seen <= tick - 10 and not asked) or reprompt:
                    asked += 1
                    if asked > 1:          # asked again: the one we gave is wrong
                        return last_line(said) or "the password was refused"
                    with contextlib.suppress(OSError):
                        os.write(primary, password.encode() + b"\r")
                    said, seen, sent_tick = "", -1, tick
                was_off = off
                if proc.poll() is not None:
                    # Drain first: ssh says why on its way out, and reporting
                    # the exit before reading that turned every failure into
                    # the same blank line.
                    drain()
                    last = last_line(said) or "ssh exited without saying why"
                    if not asked and "denied" in last.lower():
                        # It never asked. The phone offers no method we can
                        # answer, which is a setting on the phone, not here.
                        last += " — sshd on the phone allows no password:"
                        last += " check PasswordAuthentication and"
                        last += " KbdInteractiveAuthentication in sshd_config"
                    return last
                if asked and tick % 5 == 0 and await self.master_alive():
                    if gen != self._conn_gen:
                        return "ssh cancelled"
                    # Only now: a refused ssh sits there re-prompting, alive but
                    # carrying nothing, and taking that for the master is how a
                    # wrong password came back as a working connection.
                    self.master, self.master_fd = proc, primary
                    with contextlib.suppress(RuntimeError, ValueError, OSError):
                        asyncio.get_running_loop().add_reader(primary, self._drain_master, primary)
                    return ""
            return last_line(said)[:120] or "ssh did not answer"
        finally:
            if self.master is not proc:
                with contextlib.suppress(OSError):
                    os.close(primary)
                await asyncio.to_thread(_reap_force, proc)

    async def drop_master(self) -> None:
        """Close the multiplexed connection, so the next one authenticates again."""
        proc, self.master = self.master, None
        if self.master_fd is not None:
            with contextlib.suppress(RuntimeError, ValueError, OSError):
                asyncio.get_running_loop().remove_reader(self.master_fd)
            with contextlib.suppress(OSError):
                os.close(self.master_fd)
            self.master_fd = None
        if proc is not None:
            await asyncio.to_thread(_reap_force, proc)

    async def tunnel_up(self) -> bool:
        """Make sure iproxy is forwarding a local port to port 22 on the phone."""
        if not self.still_attached:
            return False
        if self.ssh_host != "127.0.0.1":       # reached over the network instead
            return True
        if self.tunnel and self.tunnel.poll() is None:
            return True
        if not self.pick_port():
            return False
        gen = self._conn_gen
        await self.drop_master()
        argv = await iproxy_argv(self.ssh_port, self.serial)
        if not self.still_attached or gen != self._conn_gen:
            return False
        try:
            # Popen, not create_subprocess_exec: the tunnel outlives this call
            # and is only ever polled and terminated, so an awaitable handle
            # for it would be a coroutine nobody is in a position to await.
            self.tunnel = tunnel = subprocess.Popen(  # noqa: ASYNC220
                argv, stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
        except OSError as exc:
            return self.no_tunnel(f"iproxy: {exc.strerror or exc}")
        try:
            # Half a second for a refused iproxy to fall over — it binds its port
            # before it has anything to say about the phone, so the bind alone is
            # not proof it will stay up.
            await asyncio.sleep(0.5)
            # Then wait for it to be listening, which is the only signal it gives
            # that it is up; it has to be, before the first ssh. Waiting for the
            # signal rather than for the clock alone is what makes this right on a
            # loaded machine, where half a second was not always enough for a
            # refused iproxy to have exited yet and the tunnel was called up.
            # port_listening, not port_free: see it for why this one connects.
            for _ in range(TUNNEL_TICKS):
                if (
                    not self.still_attached
                    or gen != self._conn_gen
                    or tunnel.poll() is not None
                    or port_listening(self.ssh_port)
                ):
                    break
                await asyncio.sleep(0.1)
            else:
                # Never bound and never exited either: reported as up before this
                # check, ssh then failed against a port nothing was listening on
                # yet, with an error that named the wrong end of the problem.
                was_ours = self.tunnel is tunnel
                if was_ours:
                    self.tunnel = None
                await asyncio.to_thread(_reap_force, tunnel)
                if was_ours and self.still_attached and gen == self._conn_gen:
                    return self.no_tunnel(f"iproxy did not start listening on port"
                                          f" {self.ssh_port} in time")
                return False
            if not self.still_attached or self.tunnel is not tunnel or gen != self._conn_gen:
                if self.tunnel is tunnel:
                    self.tunnel = None
                await asyncio.to_thread(_reap_force, tunnel)
                return False
            if tunnel.poll() is not None:
                self.tunnel = None
                # The port was free a moment ago, so this is the phone, not the
                # port: usbmux refuses a device it has no pairing record for.
                return self.no_tunnel(f"iproxy exited at once on port {self.ssh_port}"
                                      " — unlock the phone and accept the trust dialog, then r")
        except BaseException:
            if self.tunnel is tunnel:
                self.tunnel = None
            safe_killpg(getattr(tunnel, "pid", None), signal.SIGKILL, own_group=True)
            with contextlib.suppress(OSError, subprocess.SubprocessError):
                tunnel.wait(timeout=1)
            raise
        # The command line once per port, not once per tunnel: a tunnel that
        # comes up and then dies is started again by the very next poll, and
        # logging each of those put a line in the panel every three seconds for
        # as long as it flapped. That it is flapping is worth exactly one line.
        if self._tunnel_shown != self.ssh_port:
            self.write(f"[dim]$ {shlex.join(argv)}")
            self._tunnel_shown = self.ssh_port
        else:
            self.say_once("tunnel", f"the usb tunnel on port {self.ssh_port} keeps"
                          " dropping and is being started again each poll — unlock"
                          " the phone, or replug it and press r", quiet=True)
        self.said_ok("tunnel-down")     # a later failure is news again
        return True

    def pick_port(self) -> bool:
        """Make sure this panel's local port is one it can actually have.

        Checked against the other open panels and against the machine itself:
        the port is remembered per device, and a tunnel some earlier run left
        behind holds one this panel would otherwise retry every three seconds
        forever.
        """
        used = {p.ssh_port for p in self.mob.panels if isinstance(p, IosPanel) and p is not self}
        if self.ssh_port and self.ssh_port not in used and port_free(self.ssh_port):
            return True
        free = (port for port in range(IOS_SSH_PORT, IOS_SSH_PORT + 64)
                if port not in used and port_free(port))
        if (found := next(free, 0)) == 0:
            return self.no_tunnel(f"no free local port between {IOS_SSH_PORT} and"
                                  f" {IOS_SSH_PORT + 63} for the tunnel")
        self.ssh_port = found
        return True

    def no_tunnel(self, message: str) -> bool:
        """Say the tunnel will not come up, once rather than once per poll.

        The status poll asks for a tunnel every three seconds, so a phone
        whose iproxy will not start used to put an error toast and two log
        lines on screen every three seconds for as long as it stayed plugged
        in — burying whatever else the panel had to say. The same say-once the
        rest of the readings use, so u clears this one along with them.
        """
        self.say_once("tunnel-down", message)
        return False

    def no_connection(self) -> tuple[int, str]:
        """What a command reports when the master could not be opened."""
        return 1, f"no ssh connection to {self.ssh_user}@{self.ssh_host}:{self.ssh_port}"

    async def run(self, script: str, timeout: float = 15, root: bool = True) -> tuple[int, str]:
        """Run a command on the phone — as root only when it has to be.

        Reading the load, the memory, the address and the process list needs
        nothing mobile does not already have, and those are the commands this
        asks for every three seconds. Sending them through sudo bought no
        access and cost a password round trip each time — and where sudo was
        not set up at all, it was the whole reason the stats line said `?`.
        """
        if not await self.master_up():
            return self.no_connection()
        script, feed = self.as_root(script) if root else (IOS_PATH + script, b"")
        return await sh(*self.ssh_argv(script), timeout=timeout, feed=feed)

    def as_root(self, script: str) -> tuple[str, bytes]:
        """The script, and the stdin that gets it run as root.

        Through sudo where the login is not root, the way the android side goes
        through su: frida-server, /var/containers and the app bundles are all
        out of mobile's reach. `-S -p ''` makes sudo take the password from
        stdin and print no prompt of its own, so it works whether or not the
        account is NOPASSWD — and the password stays off every command line,
        where anyone on this machine could read it out of `ps`.
        """
        if self.ssh_user == "root":
            return IOS_PATH + script, b""
        # Both sides of sudo: the outer shell has to find sudo itself, which on
        # a rootless jailbreak is under /var/jb, and the shell sudo starts gets
        # secure_path instead of whatever it was handed. See IOS_PATH.
        return (f"{IOS_PATH}sudo -S -p '' sh -c {shlex.quote(IOS_PATH + script)}",
                self.password.encode() + b"\n")

    async def copy_in(self, local: str, remote: str) -> tuple[int, str]:
        """scp with the tunnel's port and the same options ssh gets."""
        if not await self.master_up():
            return self.no_connection()
        dest = f"{self.ssh_user}@{self._bracketed_host}:{remote}"
        argv = ["scp", "-r", "-P", str(self.ssh_port), *SSH_OPTS,
                "-o", "ControlMaster=no", "-o", "BatchMode=yes",
                "-o", self._ssh_control_opt(self.control_path()),
                "--", local, dest]
        self.write(f"[dim]$ {escape(shlex.join(argv))}")
        rc, out = await sh(*argv, timeout=600)
        return rc, out.strip() or ("scp failed" if rc else f"{local} -> {remote}")

    @property
    def can_stage(self) -> bool:
        # scp runs as the login user, so as mobile it cannot write where
        # frida-server has to go; sudo is what moves it there.
        return self.root and self.ssh_user != "root"

    async def pull(self, remote: str, local: str) -> tuple[int, str]:
        """Stream it out as a tar rather than copying it file by file.

        What comes off a phone is usually an app bundle: hundreds of files with
        symlinks among them, over a usb tunnel. `scp -r` asks for each one in
        turn and, since OpenSSH 9 put it on top of sftp, resolves the symlinks
        instead of copying them — so a repacked bundle is not the one that was
        on the device. One tar is one round trip and keeps the tree as it is.

        MASTG-TECH-0053 writes that tar to /tmp on the phone and scps it back.
        This pipes it instead: same archive, nothing left behind on the device.
        `local` is the directory it unpacks into, which is what both callers
        have and what scp was being handed anyway.
        """
        parent, _, name = remote.rstrip("/").rpartition("/")
        if not name or name in (".", ".."):
            return 1, "invalid path"
        if not await self.master_up():
            return self.no_connection()
        safe_name = DeviceList._safe_path(name)
        script, feed = self.as_root(
            f"tar cf - -C {shlex.quote(parent or '/')} {shlex.quote(safe_name)}")
        holder: list[subprocess.Popen[bytes]] = []
        self.write(f"[dim]$ ssh … tar cf - {escape(name)} -> {escape(local)}")
        try:
            rc, out = await asyncio.to_thread(
                _pull_tar_stream, self.ssh_argv(script), feed, Path(local), 600, holder,
            )
        except BaseException:
            if holder:
                safe_killpg(holder[0].pid, signal.SIGKILL, own_group=True)
                _reap_force(holder[0])
            raise
        return rc, out or ("pull failed" if rc else f"{remote} -> {local}")

    async def shutdown(self) -> None:
        await super().shutdown()
        await self.drop_tunnel()

    async def drop_tunnel(self) -> None:
        """Close the multiplexed ssh master and the tunnel underneath it.

        The master holds an authenticated session and the tunnel under it
        outlives everything unless it is asked to go — so both go together,
        whether the panel is closing or the login it was opened for has just
        changed.
        """
        self._conn_gen += 1
        if self.ssh_port:
            await sh(*self.ssh_argv("-O", "exit"), timeout=5)
        await self.drop_master()
        self._tunnel_shown = 0          # the next one is a new tunnel, and news
        tunnel = self.tunnel
        self.tunnel = None
        if tunnel is not None:
            await asyncio.to_thread(_reap_force, tunnel)
        if self._ssh_fallback_dir is not None:
            await asyncio.to_thread(shutil.rmtree, self._ssh_fallback_dir, ignore_errors=True)
            self._ssh_fallback_dir = None

    # ------------------------------------------------------------- the device

    async def describe(self) -> None:
        rc, out = await sh("ideviceinfo", "-u", self.serial, timeout=20)
        # Only what a run that worked printed. sh() folds stderr in, and
        # "ERROR: Could not connect: pairing" is `key: value` shaped — so an
        # untrusted phone parsed as a device with one property called ERROR,
        # and the line below, which is the whole point of it, never ran.
        #
        # Escaped where it is shown: a device name is whatever its owner typed,
        # and Static.update() has no fallback for markup it cannot parse.
        self.props = {} if rc else dict(re.findall(r"^([\w.]+): (.*)$",
                                                  out.replace("\r\n", "\n"), re.MULTILINE))
        if not self.props:
            self.fail(f"{last_line(out) or 'ideviceinfo said nothing'} for {self.serial}"
                      " — accept the trust dialog on the phone, then r")
        name = escape(self.props.get("DeviceName", "?"))
        model = escape(self.props.get("ProductType", "?"))
        version = escape(self.props.get("ProductVersion", "?"))
        self.border_title = f"{escape(short_serial(self.serial))}  {name}"
        # One ssh call for all three: whether it answers at all, whether that
        # is root, and whether this is a rootless jailbreak — which decides
        # where frida-server has to go.
        _, who = await self.run("id; [ -d /var/jb ] && echo @rootless")
        self.root = "uid=0" in who
        self.jb = "/var/jb" if "@rootless" in who else ""
        self.border_subtitle = (f"{model} · ios {version} · "
                                + ("[$success]ssh root[/]" if self.root else "[$error]no ssh[/]"))
        if self.root:
            who_host = escape(f"{self.ssh_user}@{self.ssh_host}:{self.ssh_port}")
            self.write(f"[green]ssh: root on {who_host}"
                       + (f" · rootless jailbreak, {self.jb}[/]" if self.jb else "[/]"))
        else:
            self.write(f"[red]ssh: no root as {escape(self.ssh_user)}"
                       f" — {escape(who.strip()[:120])}[/]")
            self.write("[dim]needs OpenSSH running on the phone, and sudo for a login"
                       " that is not root. [b]u[/] sets which account to use.")

    async def load_packages(self) -> None:
        """Installed apps by bundle id, with the names the syslog filters on.

        The installer's list needs nothing running on the phone and carries
        each app's executable and its bundle path — the two lookups that would
        otherwise cost a glob grep over every Info.plist on the device. The
        current command line takes those as `--attribute`; the one before it
        printed three fixed columns and had no way to ask, which is the split
        installer_takes_commands() reads.

        The apps on the phone are queried with all types (--all / list_all),
        so that apps installed through TrollStore (which iOS registers as System
        applications) are included. Built-in Apple apps (com.apple.*) are filtered
        out so the sidebar is not flooded with system utilities.
        """
        # Annotated: the two command lines answer with a different number of
        # columns, and the branch below is the whole reason this is read at all.
        columns: tuple[str, ...]
        if await installer_takes_commands():
            columns = IOS_APP_ATTRS
            args = ["list", "--all"]
            for attr in columns:
                args += ["-a", attr]
        else:
            columns = IOS_APP_COLUMNS
            args = ["-l", "-o", "list_all"]
        _, out = await sh("ideviceinstaller", "-u", self.serial, *args, timeout=90)
        # "com.foo.bar, "1.0", "Foo"" — the quotes are the tool's own, and the
        # first line it prints is the column names.
        found: set[str] = set()
        self.executables, self.bundles, self.data_containers = {}, {}, {}
        # csv, not a plain split on ", ": a quoted field (a display name such
        # as "Words, Inc") contains that exact separator, and a blind split
        # shifted every column after it.
        for fields in csv.reader(out.splitlines(), skipinitialspace=True):
            row = dict(zip(columns, (f.strip() for f in fields), strict=False))
            # is_package drops the tool's own header row along with anything
            # that is not an identifier: neither has a dot in it. Apple's own
            # bundles are dropped so the sidebar is not flooded with system apps.
            if not is_package(ident := row.get("CFBundleIdentifier", "")) \
                    or ident == "com.apple" or ident.startswith("com.apple."):
                continue
            found.add(ident)
            # The display name is listed and not kept: what an app is called on
            # the home screen is neither what it is installed as nor what its
            # process is called, and a sidebar naming apps one way here and by
            # package on android would be one list read two ways. The two that
            # are used are these — the executable for the pid and the log
            # filter, the bundle path for what is pulled off the phone.
            if executable := row.get("CFBundleExecutable"):
                self.executables[ident] = executable
            # Absolute or nothing: the path is split into `tar -C parent name`,
            # and a relative one would be taken from whatever ssh calls home.
            if (path := row.get("Path", "")).startswith("/"):
                self.bundles[ident] = path
        self.packages = sorted(found)
        self._proc_for = None
        self.proc_bundle = ""
        self.proc_name = ""
        if self.package:
            self.proc_bundle = self.bundles.get(self.package) or ""
            if executable := self.executables.get(self.package):
                self.proc_name = executable
                if self.proc_bundle:
                    self._proc_for = self.package
            elif self.proc_bundle:
                self.proc_name = self.proc_bundle.rsplit("/", 1)[-1].removesuffix(".app")
                self._proc_for = self.package
        if not found:
            self.write("[yellow]no apps listed — check that ideviceinstaller reaches"
                       f" the phone: {escape(last_line(out)) or 'it said nothing'}")

    async def stats(self) -> dict[str, str]:
        if self.master_lock.locked():
            return {"batt": self._batt, "load": "?", "mem": "?",
                    "ip": "?", "frida": "", "pid": "-"}
        # The battery comes over usbmux, so it is there even with ssh down —
        # but it is a fresh connection to the phone every time, for a number
        # that moves by the minute. Asked once every BATTERY_TICKS polls and
        # kept in between, which is the difference between one round trip per
        # three seconds and one per half minute.
        if self._batt_due <= 0:
            rc, batt = await sh("ideviceinfo", "-u", self.serial, "-q",
                                "com.apple.mobile.battery",
                                "-k", "BatteryCurrentCapacity", timeout=10)
            self._batt = (
                next((tok for tok in batt.split() if tok.isascii() and tok.isdigit()), "?")
                if rc == 0 else "?"
            )
            self._batt_due = BATTERY_TICKS
        self._batt_due -= 1
        # The marker with nothing behind it once the phone has said it has
        # none of these: the four that follow are four failed execs on the
        # phone every three seconds, and the section still has to be there —
        # its absence is what tells address() the batch never ran at all.
        probe = ("echo @ip;" if self._no_ip_tool else
                 "echo @ip; (ipconfig getifaddr en0 || ifconfig -a"
                 " || scutil --nwi || netstat -in) 2>/dev/null"
                 " || (command -v ipconfig || command -v ifconfig"
                 " || command -v scutil || command -v netstat) >/dev/null 2>&1"
                 " || echo @no_ip_tool;")
        batch = ("echo @load; sysctl -n vm.loadavg;"
                 "echo @mem; sysctl -n hw.memsize; vm_stat;"
                 # Four tries in that probe, because none of them is on
                 # every phone: ipconfig answers with the address alone,
                 # ifconfig with every interface — cellular is pdp_ip0, and
                 # the loopback it lists first is dropped by the pattern in
                 # address() — while scutil and netstat are what is left on a
                 # phone that has neither. A phone with none of the four is
                 # answered from this machine's arp table instead: see
                 # wifi_address(). Unfiltered on purpose: piping any of them
                 # into grep found nothing at all on a phone that has no grep,
                 # which is most of them.
                 + probe +
                 f"echo @ps; {self.frida_ps};")
        _, out = await self.run(batch, root=False)
        s = sections(out)
        # An ssh that never opened reads exactly like a phone whose sysctl is
        # not on the PATH; both come back here as nothing arriving. The marker
        # and not the exit status, for the reason the android side gives.
        self.say_stats("load" in s, out, "over ssh")
        return {
            "batt": self._batt,
            "load": first(s, "load", r"([\d.]+)") or "?",
            "mem": ios_memory(s.get("mem", [])),
            "ip": await self.address(s),
            "frida": self.frida_in(s.get("ps", [])) or "",
            # iOS runs an app as the executable inside its bundle, not as its
            # bundle id: the name is resolved once in package_chosen(), and the
            # process table already fetched above carries its full path.
            "pid": pid_of(s.get("ps", []), self.proc_name, self.proc_bundle) or "-",
        }

    async def address(self, s: dict[str, list[str]]) -> str:
        """What the stats line's address row says, in four falling steps.

        The phone's own answer; failing that the host this panel reaches it on,
        which is the phone's address when it is not the tunnel's loopback;
        failing that this machine's arp table; and failing all of those `usb`,
        because a phone on the end of a cable with nothing on the network has
        no address to show — which is worth the row more than a dash is. `?`
        stays for the reading that never happened at all.
        """
        # The phone's own answer: any address but the loopback, out of a bare
        # ipconfig line, a whole ifconfig dump, scutil's summary or netstat's
        # table.
        mine = first(s, "ip", r"(?<![./\d])(?!127\.|0\.|255\.)(\d{1,3}(?:\.\d{1,3}){3})(?![./\d])")
        said = " ".join(ln.strip() for ln in s.get("ip", []) if ln.strip())
        # A phone either has one of those commands or it does not, so once it
        # has said which, the answer is kept for as long as the panel is open —
        # and the probe stops being sent with it. Closing the panel is what
        # asks again, which is the right price: four failed execs every three
        # seconds against a reading that does not change on a given phone.
        #
        # ssh folds the far end's stderr into whichever section is open when
        # it lands, so the saying itself comes and goes from one poll to the
        # next even though the phone does not — and reading each poll on its
        # own put this line in the log every few seconds and flickered the row
        # between an address and `usb`.
        if "no_ip_tool" in s or not_there(said):
            self._no_ip_tool = True
        if mine:
            self._no_ip_tool = False
            return mine
        # Only if the batch ran: with ssh down, naming the address the panel
        # was pointed at would be the one row claiming to know something while
        # every other one says ?.
        if "ip" not in s:
            return "?"
        if self.ssh_host != "127.0.0.1":
            return self.ssh_host
        # Only when the phone has said it has no such command. An empty section
        # means one of them ran and found no address, and the arp table would
        # answer that with a stale entry from when the phone was last on the
        # network.
        if self._no_ip_tool:
            # Once every BATTERY_TICKS polls, like the battery: an arp lookup
            # is local and cheap, but not three seconds' worth of cheap.
            if self._arp_due <= 0:
                self._arp, self._arp_due = await self.wifi_address() or "", BATTERY_TICKS
            self._arp_due -= 1
            if self._arp:
                return self._arp
        # `usb` and nothing said. The phone is on the end of a cable, usbmux
        # carries no address of its own — lockdownd hands out the wifi MAC and
        # never the lease — and which of ipconfig, ifconfig, scutil and netstat
        # this jailbreak left out is not something anybody can act on. The row
        # says what there is, which is the cable; u points the panel at the
        # phone by address instead, and the readme says so.
        return "usb"

    async def wifi_address(self) -> str | None:
        """The phone's address off this machine's arp table, by its wifi MAC.

        A phone with none of ipconfig, ifconfig, scutil or netstat on it can
        still be found from here, as long as the two are on the same network
        and have spoken: lockdownd hands out the wifi MAC over usbmux, and the
        arp table maps that to the address the router gave the phone.

        `ip neigh` first because arp is deprecated on linux and missing on
        some distributions; arp is what answers on macOS.
        """
        if not (mac := self.props.get("WiFiAddress", "")):
            return None
        want = mac_key(mac)
        _, out = await sh("sh", "-c", "ip neigh show 2>/dev/null || arp -an", timeout=5)
        for line in out.splitlines():
            if not any(want == mac_key(tok) for tok in line.split() if tok.count(":") == 5):
                continue
            if m := re.search(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b", line):
                return m.group(1)
        return None

    async def package_chosen(self) -> None:
        """Find the executable and bundle the app runs as, for the pid in the stats line.

        Off the app list where the installer gave it, which is instant and
        needs nothing on the phone. Failing that the glob grep behind
        bundle_dir(), which takes seconds on a phone with a few hundred apps —
        fine once when the app is picked, hopeless in a poll that runs every
        three seconds.
        """
        pkg = self.package or ""
        self._proc_for = None
        self.proc_name = ""
        self.proc_bundle = self.bundles.get(pkg) or ""
        if not self.proc_bundle and pkg:
            found_bundle = await self.bundle_dir(pkg=pkg)
            if (self.package or "") != pkg:
                return
            self.proc_bundle = found_bundle
        if executable := self.executables.get(pkg):
            self.proc_name = executable
        elif self.proc_bundle:
            self.proc_name = self.proc_bundle.rsplit("/", 1)[-1].removesuffix(".app")
        else:
            self.proc_name = ""
        self._proc_for = pkg
        if pkg and not self.proc_name:
            self.write(f"[yellow]{escape(pkg)}: no bundle on this phone"
                       " — no pid and no log filter; pick it again to look once more")

    async def system_info(self) -> None:
        self.write(f"[b]system  {escape(self.serial)}[/]")
        for key in ("DeviceName", "ProductType", "ProductVersion", "BuildVersion",
                    "CPUArchitecture", "SerialNumber", "WiFiAddress", "TimeZone"):
            # Padded past the longest key there is, and a space after it:
            # cpuarchitecture is fifteen characters, so a narrower column ran
            # every name straight into its own value.
            self.write(f"  [b]{key.lower():<15}[/] {escape(self.props.get(key, '-'))}")
        # No screen row to match the android dump's: lockdownd has no
        # dependable key for the display size across versions, and a guess in a
        # summary of what the device is would be worse than its absence.
        batch = ("echo @kernel; uname -a;"
                 "echo @uptime; uptime;"
                 "echo @storage; df -h / /var;"
                 # ipconfig alone, unlike the four the stats line falls
                 # through: an `ifconfig -a` dump is forty lines, and
                 # dump_sections puts a row on one. A phone without it reads
                 # `-`, which is what every other row here does for a command
                 # the device has not got.
                 "echo @net; ipconfig getifaddr en0;"
                 "echo @jailbreak; ls -d /var/jb /Applications/Sileo.app"
                 " /Applications/Cydia.app /var/jb/Applications/Sileo.app 2>/dev/null;"
                 "echo @dpkg; command -v dpkg apt;"
                 f"echo @ps; {self.frida_ps};")
        _, out = await self.run(batch, timeout=30, root=False)
        # Fifteen, the width the lockdownd keys above are padded to: one dump,
        # one column, whichever half of it a row came from.
        self.dump_sections(sections(out), 15)
        # The same shape as the android dump's root row: what it is, then
        # whether that reaches root.
        self.write(f"  [b]{'ssh':<15}[/] "
                   f"{escape(f'{self.ssh_user}@{self.ssh_host}:{self.ssh_port}')}"
                   + ("  [green]root: yes[/]" if self.root else "  [red]root: no[/]"))

    async def frida_blocker(self) -> str | None:
        if self.root:
            return None
        return (f"frida-server needs root, and {self.ssh_user}@{self.ssh_host} has none"
                " — u sets which account to log in as; mobile needs sudo on the phone")

    async def install(self, path: str) -> tuple[int, str]:
        safe_path = DeviceList._safe_path(path)
        verb = ["install", safe_path] if await installer_takes_commands() else ["-i", safe_path]
        args = ["ideviceinstaller", "-u", self.serial, *verb]
        self.write(f"[dim]$ {escape(shlex.join(args))}")
        rc, out = await sh(*args, timeout=900)
        # ideviceinstaller says "Install: Complete" and means it; anything else
        # with a zero status is a refusal it printed on the way out.
        if rc == 0 and "Complete" not in out:
            rc = 1
        # The two refusals every unsigned ipa gets. Nothing here can sign an
        # app — that needs a certificate — so the fix is on the phone, and it
        # is worth naming rather than leaving as an error code.
        if ("ApplicationVerificationFailed" in out
                or "MismatchedApplicationIdentifierEntitlement" in out):
            out += ("\n  the ipa is not signed for this device: install AppSync Unified"
                    " on the phone, or sign the ipa first")
        elif "iTunesMetadata" in out:
            out += ("\n  the ipa has no iTunesMetadata.plist — one repacked off a device"
                    " never does; AppSync Unified installs it anyway")
        return rc, out.strip() or ("ideviceinstaller failed" if rc else "installed")

    async def existing_exports(self, dest: str, *, pkg: str | None = None) -> list[Path]:
        """Paths of any ipa files that already exist in dest."""
        target_pkg = pkg or self.package
        ipa = Path(dest) / f"{target_pkg or 'app'}.ipa"
        return [ipa] if ipa.exists() else []

    async def save_app(self, dest: str, *, pkg: str | None = None) -> None:
        """Copy the installed bundle off the phone and repack it as an ipa.

        An ipa is a zip with the bundle under Payload/, which is why the copy
        goes into a directory of that name and the whole thing is zipped on
        the host — no zip, tar or free space needed on the phone. The binary
        inside is still FairPlay-encrypted unless the app was decrypted on the
        device, which is what frida-ios-dump and bagbak are for.
        """
        target_pkg = pkg or self.package
        if not (bundle := await self.bundle_dir(pkg=target_pkg)):
            self.fail(f"{target_pkg}: no bundle on this phone under"
                      " /var/containers/Bundle/Application or /Applications")
            return
        try:
            staged = Path(tempfile.mkdtemp(prefix="moabile-ipa-"))
            payload = staged / "Payload"
            payload.mkdir()
        except OSError as exc:              # no room, or nowhere to write
            self.fail(f"nowhere to stage {target_pkg}: {exc.strerror or exc}")
            return
        try:
            rc, out = await self.pull(bundle, str(payload))
            if rc != 0:
                self.fail(out)
                return
            ipa = Path(dest) / f"{target_pkg or 'app'}.ipa"
            tmp_zip: Path | None = None
            self.write(f"zip     {escape(bundle)} -> [b]{escape(str(ipa))}[/]")
            try:
                # In a thread: zipping a few hundred megabytes on the event
                # loop freezes every panel until it finishes. Beside the
                # destination rather than in /tmp, so the rename below stays
                # on one filesystem and cannot half-copy.
                fd, tmp_name = tempfile.mkstemp(
                    prefix=f".{target_pkg or 'app'}-", suffix=".zip", dir=dest,
                )
                os.close(fd)
                tmp_zip = Path(tmp_name)
                await asyncio.to_thread(_zip_dir_preserving_symlinks, staged, tmp_zip)
                tmp_zip.replace(ipa)
            except OSError as exc:              # no room, or nowhere to write
                # Half an archive in the directory the user picked is worse
                # than none: it looks like an ipa and is not one.
                self.fail(f"{tmp_zip or dest}: {exc.strerror or exc}")
                return
            finally:
                if tmp_zip is not None:
                    tmp_zip.unlink(missing_ok=True)
            self.write(f"saved   {escape(str(ipa))} ({ipa.stat().st_size // 1024} KiB)"
                       " [dim]— binary still encrypted unless the app was decrypted[/]")
        finally:
            # In a thread like the zip above: a staged bundle is the whole app,
            # and unlinking a few hundred megabytes of it on the event loop
            # freezes every panel for as long as it takes.
            await asyncio.to_thread(shutil.rmtree, staged, ignore_errors=True)

    async def shell_argv(self) -> tuple[list[str], str]:
        """An ssh session in the pane, password prompt and all.

        batch=False here alone among the commands: the master is brought up
        first so there is normally nothing to answer, but if it could not be
        opened this is the one place a prompt can still be typed into.
        """
        if not await self.master_up() and self.ssh_host == "127.0.0.1":
            async with self.master_lock:
                if not await self.tunnel_up():
                    return [], ""
        if self.ssh_port <= 0:
            return [], ""
        return (self.ssh_argv(batch=False),
                f"ssh -p {self.ssh_port} {self.ssh_user}@{self.ssh_host}")

    async def set_login(self) -> None:
        """Ask which account reaches this phone.

        A jailbreak usually refuses root over ssh and leaves only `mobile`,
        whose password is the one every jailbreak ships with — so that is what
        this starts from. Nothing is installed on the phone to make it easier:
        the password opens one connection, the rest ride it, and sudo covers
        what mobile cannot reach on its own.
        """
        was = f"{self.ssh_user}@{self._bracketed_host}:{self.ssh_port or IOS_SSH_PORT}"
        answer = await self.mob.push_screen_wait(AskScreen(
            f"ssh login for {self.serial}", was,
            "user@host:port — 127.0.0.1 goes down the usb tunnel, any other host over"
            " the network. mobile is the account most jailbreaks leave open; root"
            " is usually refused, and sudo covers the difference."))
        if not (answer := (answer or "").strip()) or not self.still_attached:
            return
        user, _, rest = answer.partition("@")
        host, _, port = rest.rpartition(":")
        valid_user = bool(re.fullmatch(r"[A-Za-z0-9._-]+", user)) and not user.startswith("-")
        parsed_host = _parse_ssh_host(host)
        valid_port = port.isascii() and port.isdigit() and 1 <= int(port) <= 65535
        if not (valid_user and parsed_host and valid_port):
            self.fail(f"{answer}: expected user@host:port")
            return
        # The tunnel and the multiplexed master belong to the old login.
        self._conn_gen += 1
        async with self.master_lock:
            await self.drop_tunnel()
            if not self.still_attached:
                return
            self.ssh_user, self.ssh_host, self.ssh_port = user, parsed_host, int(port)
            # A login this panel has not used yet starts from the default again,
            # and nothing said about the last one is news held over this one.
            self.password, self.master_said = IOS_DEFAULT_PASSWORD, False
            self._no_ip_tool = False
            self.say_again()
        who_login = escape(f"{self.ssh_user}@{self._bracketed_host}:{self.ssh_port}")
        self.write(f"ssh login [b]{who_login}[/]"
                   + ("" if user == "root" else "  [dim]— commands go through sudo[/]"))
        await self.load()

    def mirror_argv(self, index: int) -> list[str]:
        # ioscpy has no geometry flags, so unlike scrcpy the windows are not
        # tiled: it opens where it opens.
        return ["ioscpy", "--device", self.serial]

    async def mirror_ready(self) -> tuple[bool, str]:
        """ioscpy requires its server tweak (com.ioscpy.device / ioscpyd) on the phone."""
        if not await self.master_up():
            self.write(
                "[dim]ioscpy requires its server tweak installed on the phone "
                "(repo: https://lautarovculic.github.io/ioscpy-repo/)[/]"
            )
            return True, ""
        cmd = (
            "[ -x /var/jb/usr/bin/ioscpyd ] || [ -x /usr/bin/ioscpyd ] || "
            "[ -f /var/jb/Library/MobileSubstrate/DynamicLibraries/ioscpyhook.dylib ] || "
            "[ -f /Library/MobileSubstrate/DynamicLibraries/ioscpyhook.dylib ] || "
            "dpkg -s com.ioscpy.device 2>/dev/null | grep -q 'install ok installed'"
        )
        rc, _ = await self.run(cmd, root=False)
        if rc != 0:
            return False, "server tweak not found on device"
        return True, ""

    async def log_command(self, pid: str) -> list[str]:
        """idevicesyslog, whole, with the pid applied on this side of the cable.

        The tool's own filter is `-p`, and it matches process *names*: a
        second process called something similar comes with it, and the name is
        not the bundle id either — an app shown as "My App" runs as MyApp. So
        it is not used at all. Every line carries the pid in brackets right
        after the process name, and the panel keeps the lines holding `[pid]`
        and drops the rest. The bracket anchors it: [4600] is not [14600].
        """
        self.log_keep = f"[{pid}]" if pid else ""
        # MASTG-TECH-0060: idevicesyslog is a system log collector, and debug
        # and info level entries from the unified log may never reach it.
        self.write("[dim]syslog carries what reaches the unified log:"
                   " debug and info entries may be missing[/]")
        return ["idevicesyslog", "-u", self.serial]

    async def app_pid(self) -> str | None:
        """Whether the selected app is running, and as which pid.

        The process table, like the stats line — where this used to be
        `frida-ps -a`, which is a python program that cannot answer at all
        until frida-server is up, and this question is asked before it is.
        """
        if self._proc_for != (self.package or ""):
            await self.package_chosen()
        _, out = await self.run(IOS_PS, root=False)
        return pid_of(out.splitlines(), self.proc_name, self.proc_bundle)

    def _server_version_candidates(self) -> list[str]:
        if self._detected_server_path:
            return [self._detected_server_path]
        alt = "/usr/sbin/frida-server" if self.jb else "/var/jb/usr/sbin/frida-server"
        return [self.server_path, alt]

    async def server_bytes(self) -> int | None:
        """The server's size, but only with the agent there beside it.

        frida-server loads the agent from a fixed path next to itself and is
        inert without it: a binary on its own would come up, hold the port and
        fail to inject into anything, with nothing saying why. So it is
        reported as nothing there at all, which pushes both files rather than
        offering to start half an installation.
        """
        size = await super().server_bytes()
        detected: str | None = None
        if size is None:
            alt = "/usr/sbin/frida-server" if self.jb else "/var/jb/usr/sbin/frida-server"
            rc, out = await self.run(f"[ -f {alt} ] && wc -c < {alt}")
            if rc == 0 and (
                s := next(
                    (int(tok) for tok in out.split() if tok.isascii() and tok.isdigit()),
                    None,
                )
            ):
                size = s
                detected = alt
        if size is None:
            self._detected_server_path = None
            return None
        agent_paths = dict.fromkeys([
            f"{self.server_junk}/frida-agent.dylib",
            f"{self.jb}/usr/lib/frida-1.0/frida-agent.dylib",
            "/var/jb/usr/lib/frida/frida-agent.dylib",
            "/var/jb/usr/lib/frida-1.0/frida-agent.dylib",
            "/usr/lib/frida/frida-agent.dylib",
            "/usr/lib/frida-1.0/frida-agent.dylib",
        ])
        rc, _ = await self.run(" || ".join(f"[ -f {p} ]" for p in agent_paths))
        if rc != 0:
            self._detected_server_path = None
            return None
        self._detected_server_path = detected
        return size

    @staticmethod
    def _unpack_binaries(unpacked: Path) -> tuple[Path | None, Path | None]:
        server_candidate = unpacked / "var/jb/usr/sbin/frida-server"
        server_local = (
            server_candidate
            if server_candidate.is_file()
            else next((p for p in unpacked.rglob("frida-server") if p.is_file()), None)
        )
        agent_local = next((p for p in unpacked.rglob("frida-agent.dylib") if p.is_file()), None)
        return server_local, agent_local

    async def _unpack_failed(self, unpacked: Path, msg: str, deb: Path | None = None) -> None:
        """An unpacked cache dir this incomplete must not be reused as "cached"."""
        await asyncio.to_thread(shutil.rmtree, unpacked, ignore_errors=True)
        if deb is not None:
            with contextlib.suppress(OSError):
                deb.unlink(missing_ok=True)
        self.fail(msg)

    async def server_files(self, ver: str, arch: str) -> list[tuple[Path, str]] | None:
        """The two files out of frida's iOS package, unpacked on the host.

        There has been no `frida-server-<ver>-ios-<arch>.xz` for some time —
        asking for one is a 404 — and the .deb that replaced it is not just a
        rename: frida-server loads its agent from a fixed path beside it, so
        pushing the server on its own gets a process that starts and then
        cannot inject into anything.

        The package is built for a rootless jailbreak, with everything under
        /var/jb. On a rootful one that prefix is stripped, which is the same
        `jb` the rest of this class already keys off.
        """
        archs = [arch]
        if arch == "arm64":
            archs.append("arm")

        def cached_unpacked(a: str) -> Path | None:
            p = CACHE / f"frida-{ver}-{self.frida_platform}-{a}"
            if p.is_dir():
                self.write(f"cached  [b]{escape(str(p))}[/]")
                return p
            return None

        fetched = await self._fetch_arch_file(
            ver, archs,
            lambda a: f"frida_{ver}_{self.frida_platform}-{a}.deb",
            lambda a: f"{FRIDA_RELEASES}/{ver}/frida_{ver}_{self.frida_platform}-{a}.deb",
            extra_cached=cached_unpacked,
        )
        if not fetched:
            return None

        chosen_arch, _ = fetched
        unpacked = CACHE / f"frida-{ver}-{self.frida_platform}-{chosen_arch}"
        deb = CACHE / f"frida_{ver}_{self.frida_platform}-{chosen_arch}.deb"

        lock = _DOWNLOAD_LOCKS.setdefault(unpacked, asyncio.Lock())
        async with lock:
            if not unpacked.is_dir():
                tmp_unpack: Path | None = None
                try:
                    try:
                        tmp_unpack = Path(tempfile.mkdtemp(prefix=f".{unpacked.name}.", dir=CACHE))
                        inside = await asyncio.to_thread(unpack_deb, deb, tmp_unpack)
                    except (OSError, ValueError, tarfile.TarError) as exc:
                        if tmp_unpack is not None:
                            await self._unpack_failed(tmp_unpack, f"{deb.name}: {exc}", deb)
                            tmp_unpack = None
                        else:
                            self.fail(f"{deb.name}: {exc}")
                        return None
                    srv, agt = self._unpack_binaries(tmp_unpack)
                    if srv is None:
                        await self._unpack_failed(
                            tmp_unpack, f"{deb.name} did not contain frida-server", deb,
                        )
                        tmp_unpack = None
                        return None
                    if agt is None:
                        await self._unpack_failed(
                            tmp_unpack, f"{deb.name} did not contain frida-agent.dylib", deb,
                        )
                        tmp_unpack = None
                        return None
                    try:
                        tmp_unpack.replace(unpacked)
                    except OSError as exc:
                        await self._unpack_failed(tmp_unpack, f"{unpacked}: {exc}")
                        tmp_unpack = None
                        return None
                    tmp_unpack = None
                    self.write(f"unpack  {len(inside)} files from [b]{escape(deb.name)}[/]")
                finally:
                    if tmp_unpack is not None:
                        await asyncio.to_thread(shutil.rmtree, tmp_unpack, ignore_errors=True)

            server_local, agent_local = self._unpack_binaries(unpacked)
            if server_local is None:
                await self._unpack_failed(unpacked, f"{deb.name} did not contain frida-server")
                return None
            if agent_local is None:
                await self._unpack_failed(
                    unpacked, f"{deb.name} did not contain frida-agent.dylib",
                )
                return None

        # Build remote agent path preserving directory structure
        # (e.g. usr/lib/frida-1.0/frida-agent.dylib)
        agent_rel = agent_local.relative_to(unpacked)
        agent_sub = str(agent_rel).removeprefix("var/jb/").lstrip("/")
        remote_agent = f"{self.jb}/{agent_sub}"
        remote_server = f"{self.jb}/usr/sbin/frida-server"

        return [(server_local, remote_server), (agent_local, remote_agent)]

    @staticmethod
    def _extract_plists(out: str) -> list[str]:
        seen: dict[str, str] = {}
        for ln in out.splitlines():
            if (
                "Permission denied" not in ln
                and "No such file" not in ln
                and (m := re.search(r"(/[^:\r\n]*?\.plist)\b", ln.strip()))
                and "*" not in (p := m.group(1))
            ):
                seen.setdefault(p.removeprefix("/private"), p)
        return list(seen.values())

    async def _read_plist_ids(self, paths: list[str]) -> dict[str, set[str]]:
        """Decode plists on host via plistlib so container ownership is verified fail-closed."""
        out_map: dict[str, set[str]] = {p: set() for p in paths}
        for i in range(0, len(paths), 30):
            chunk = paths[i : i + 30]
            quoted = " ".join(shlex.quote(p) for p in chunk)
            script = (
                "command -v base64 >/dev/null 2>&1 || exit 127; "
                f"for f in {quoted}; do "
                'printf \'@plist %s\\n\' "$f"; '
                '[ -r "$f" ] && base64 2>/dev/null < "$f"; '
                'printf \'\\n@endplist\\n\'; '
                "done"
            )
            rc, out = await self.run(script, timeout=30, root=True)
            if rc == 127 or (not_there(out) and "@plist " not in out):
                self.say_once(
                    "base64",
                    "no base64 on the phone: app container plists cannot be decoded",
                    quiet=True,
                )
                break
            cur_path: str | None = None
            buf: list[str] = []
            for raw_ln in out.splitlines():
                ln = raw_ln.strip()
                if ln.startswith("@plist "):
                    cur_path = ln.removeprefix("@plist ")
                    buf = []
                elif ln == "@endplist":
                    if cur_path is not None and buf:
                        with contextlib.suppress(Exception):
                            raw = base64.b64decode("".join(buf), validate=True)
                            data = plistlib.loads(raw)
                            if isinstance(data, dict):
                                out_map[cur_path] = {
                                    val for k in ("CFBundleIdentifier", "MCMMetadataIdentifier")
                                    if isinstance((val := data.get(k)), str) and val
                                }
                    cur_path = None
                    buf = []
                elif cur_path is not None and ln:
                    buf.append(ln)
        return out_map

    async def _verified_plist_dirs(
        self, plists: list[str], match: Callable[[str, str], bool],
    ) -> list[str]:
        if not plists:
            return []
        ids_by_path = await self._read_plist_ids(plists)
        return [
            p.rsplit("/", 1)[0]
            for p in plists
            if any(match(p, ident) for ident in ids_by_path.get(p, ()))
        ]

    async def _find_containers(
        self,
        roots: str,
        maxdepth: int,
        target: str,
        match: Callable[[str, str], bool],
    ) -> list[str]:
        find_cmd = (
            "command -v grep >/dev/null 2>&1 || exit 127; "
            f"find {roots} -maxdepth {maxdepth} "
            "-name .com.apple.mobile_container_manager.metadata.plist "
            f"-exec grep {self._package_grep_flags(target)} {{}} + 2>/dev/null"
        )
        rc, out = await self.run(find_cmd, timeout=120, root=True)
        found = self._extract_plists(out)
        if not found and (rc == 127 or not_there(out)):
            self.say_once("grep", "no grep on the phone: an app's bundle and data"
                          " directory cannot be searched for", quiet=True)
        return await self._verified_plist_dirs(found, match)

    async def dir_holding(self, plists: str, *, pkg: str | None = None) -> str:
        """The directory of the first plist naming the selected package, or "".

        grep, not a plist parser: the identifier sits as a plain string inside
        a binary Info.plist, and this is one command instead of a download and
        a parse per installed app. It is also the one thing here that needs
        grep on the phone, and a phone that has not got it would otherwise
        answer exactly like one where the app is not installed.
        """
        target = pkg or self.package
        if not target:
            return ""
        # Fixed string match (-F): in bplist00, the byte immediately following the bundle
        # identifier string is an object marker byte (often 0x50-0x5F, ASCII 'P'-'_' for the
        # next key like MCMMetadataUUID), which causes regex word-boundary checks to fail.
        # Container directories are protected by sandbox entitlements from the mobile user,
        # so this search must always run as root.
        cmd = f"grep -alsF {shlex.quote(target)} {plists} 2>/dev/null"
        rc, out = await self.run(cmd, timeout=120, root=True)
        found = self._extract_plists(out)
        # grep is the one thing here that has to be on the phone, and a
        # jailbreak that left it out cannot be told from an app that is not
        # installed unless this is said. Once, and in our own words: what the
        # shell called it is not the point.
        #
        # The status and not only the words: the 2>/dev/null above is there for
        # the globs that match nothing, and it takes the shell's own "not
        # found" with them — so on most phones the only thing left saying which
        # of the two happened is the 127 every shell exits with for a command
        # it could not run.
        if not found and (rc == 127 or not_there(out)):
            self.say_once("grep", "no grep on the phone: an app's bundle and data"
                          " directory cannot be searched for", quiet=True)
        elif not found and rc != 0 and out.strip():
            self.write(f"[yellow]{escape(out.strip()[:120])}")
        dirs = await self._verified_plist_dirs(found, lambda _p, ident: ident == target)
        return dirs[0] if dirs else ""

    async def bundle_dir(self, *, pkg: str | None = None) -> str:
        """The .app the selected package was installed as, or "" if not found.

        The app list carries it where the installer is new enough to be asked
        (see load_packages); the search below is for where it is not. Both
        places an app can live — /var/containers for anything installed,
        /Applications for the system ones and whatever the jailbreak put there.
        """
        target = pkg or self.package
        if not target:
            return ""
        if path := self.bundles.get(target):
            return path
        found = await self.dir_holding(
            "/var/containers/Bundle/Application/*/*.app/Info.plist"
            " /Applications/*.app/Info.plist"
            # Only where it is a second place to look: on a rootful jailbreak
            # jb is empty and this is the line above written twice, which is
            # one more sweep of every Info.plist on the phone for nothing.
            + (f" {self.jb}/Applications/*.app/Info.plist" if self.jb else ""),
            pkg=target,
        )
        if found:
            self.bundles[target] = found
        return found

    async def data_dir(self, *, pkg: str | None = None) -> str:
        """The app's Data container, which is not the bundle it was installed from.

        An iOS app has two containers with two different UUIDs — MASTG-TECH-0059
        — and only the second holds Documents, Library and the databases. The
        guide reads the pair out of `ipainstaller -i`, which is one more thing
        that has to be on the phone; every Data container instead carries a
        metadata plist with the bundle id inside it, so it can be found the
        same way the bundle already is.
        """
        target = pkg or self.package
        if not target:
            return ""
        if path := self.data_containers.get(target):
            return path
        pat = (
            "/var/mobile/Containers/Data/Application/*"
            "/.com.apple.mobile_container_manager.metadata.plist"
        )
        if found := await self.dir_holding(pat, pkg=target):
            self.data_containers[target] = found
            return found

        # Fallback using find in case wildcard glob does not expand in the remote shell
        dirs = await self._find_containers(
            "/var/mobile/Containers/Data/Application",
            2, target, lambda _p, ident: ident == target,
        )
        if dirs:
            self.data_containers[target] = dirs[0]
            return dirs[0]
        return ""

    def _package_grep_flags(self, pkg: str | None = None) -> str:
        return f"-alsF -e {shlex.quote(pkg or self.package or '')}"

    async def app_group_dirs(self, *, pkg: str | None = None) -> list[str]:
        """Find any shared AppGroup containers associated with this package.

        Modern iOS apps frequently store preferences (UserDefaults with suite names)
        and databases inside shared AppGroup containers rather than their primary
        data directory.
        """
        target = pkg or self.package
        if not target:
            return []
        return await self._find_containers(
            "/var/mobile/Containers/Shared/AppGroup",
            2,
            target,
            lambda _p, ident: (
                ident in (target, f"group.{target}") or ident.startswith(f"group.{target}.")
            ),
        )

    async def all_data_dirs(self, *, pkg: str | None = None) -> list[str]:
        """Find all matching Data container directories for the selected package.

        An app might have multiple data containers due to reinstallations, extensions,
        or different container locations. Wiping all of them ensures no stale or active
        container is left behind.
        """
        target = pkg or self.package
        if not target:
            return []
        return await self._find_containers(
            "/var/mobile/Containers/Data/Application "
            "/var/mobile/Containers/Data/PluginKitPlugin",
            3,
            target,
            lambda p, ident: (
                ident == target
                or ("/PluginKitPlugin/" in p and ident.startswith(f"{target}."))
            ),
        )

    _CLEAR_RESERVED = frozenset({
        "preferences", "library", "application support", "caches", "webkit",
        "cookies", "httpstorages", "saved application state", "splashboard",
        "syncedpreferences", "safari", "keyboard", "mail", "accounts",
        "identityservices", "logs", "mediastream", "mobileinstallation",
        "voiceservices", "passbooks", "system", "apple", "springboard",
        "mobile", "root", "daemon", "server", "cfprefsd", "launchd",
        "trustd", "securityd", "notifyd", "wifid", "kernel", "ssh",
        "sshd", "bash", "sh", "zsh", "python", "frida", "frida-server",
        "objection", "client", "service", "manager", "agent", "helper",
        "plugin", "extension", "share", "group", "data", "bundle",
        "application", "test", "main", "debug", "ios", "app",
        "com", "org", "net", "edu", "gov", "mil", "int", "io", "co", "me", "dev",
        "google", "meta", "facebook", "microsoft",
    })
    _CONTAINER_RE = re.compile(
        r"^(/private)?/var/mobile/Containers/"
        r"(Data/(Application|PluginKitPlugin)|Shared/AppGroup)/(?!\.\.?$)[^/]+$"
    )

    @staticmethod
    def _escape_ere(text: str) -> str:
        return re.sub(r"([.^$*+?()[\]{}|\\])", r"\\\1", text)

    @classmethod
    def _clear_app_plan(
        cls, pkg: str, proc_name: str, bdir: str, target_dirs: list[str],
    ) -> tuple[list[str], list[str], int]:
        candidates = [pkg] + ([proc_name] if proc_name else [])
        tokens: list[str] = []
        seen: set[str] = set()
        for cand in candidates:
            for variant in (cand, cand.lower()):
                c = variant.strip()
                if (
                    len(c) >= 3
                    and ".." not in c
                    and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_. -]*", c)
                    and c.lower() not in cls._CLEAR_RESERVED
                    and c not in seen
                ):
                    seen.add(c)
                    tokens.append(c)

        kill_cmds: list[str] = []
        if bdir and len(bdir) > 5:
            kill_cmds.append(
                f"pkill -9 -f {shlex.quote(cls._escape_ere(bdir))} 2>/dev/null || true"
            )
        for tok in tokens:
            t_q = shlex.quote(tok)
            kill_cmds.append(f"killall -9 {t_q} 2>/dev/null || true")
            kill_cmds.append(f"pkill -9 -x {t_q} 2>/dev/null || true")

        parts: list[str] = []
        valid_containers = 0
        for d in target_dirs:
            if not cls._CONTAINER_RE.fullmatch(d):
                continue
            valid_containers += 1
            dq = shlex.quote(d)
            parts.append(
                f"(cd {dq} && "
                "find . -mindepth 1 -maxdepth 1 "
                "! -name .com.apple.mobile_container_manager.metadata.plist "
                "-exec rm -rf {} + && "
                "mkdir -p Documents Library/Preferences tmp && "
                "chown -R mobile:mobile Documents Library tmp)"
            )

        base_paths = ("/var/mobile", "/var/root", "/var/jb/var/mobile", "/var/jb/var/root")
        rm_targets: list[str] = []
        for base in base_paths:
            for tok in tokens:
                t_q = shlex.quote(tok)
                if "." in tok:
                    rm_targets.append(f"{base}/Library/{t_q}")
                byhost_pat = (
                    f"{base}/Library/Preferences/ByHost/{t_q}."
                    + "[0-9A-Fa-f]" * 8
                    + "*.plist"
                )
                rm_targets.extend([
                    f"{base}/Library/Preferences/{t_q}.plist",
                    f"{base}/Library/Preferences/{t_q}.plist.*",
                    byhost_pat,
                    f"{base}/Library/SyncedPreferences/{t_q}.plist",
                    f"{base}/Library/SyncedPreferences/{t_q}.plist.*",
                    f"{base}/Library/Application\\ Support/{t_q}",
                    f"{base}/Library/Caches/{t_q}",
                    f"{base}/Library/WebKit/{t_q}",
                    f"{base}/Library/Cookies/{t_q}.binarycookies",
                    f"{base}/Library/HTTPStorages/{t_q}",
                    f"{base}/Library/HTTPStorages/{t_q}.binarycookies",
                    f"{base}/Library/Saved\\ Application\\ State/{t_q}.savedState",
                    f"{base}/Library/SplashBoard/Snapshots/{t_q}",
                ])

        for tok in tokens:
            t_q = shlex.quote(tok)
            for tmp_base in ("/tmp", "/var/tmp", "/var/jb/tmp"):
                rm_targets.append(f"{tmp_base}/{t_q}")

        for i in range(0, len(rm_targets), 25):
            chunk = " ".join(rm_targets[i : i + 25])
            parts.append(f"{{ rm -rf -- {chunk} 2>/dev/null || true; }}")

        for tok in tokens:
            if "." in tok or tok == proc_name:
                parts.append(f"{{ defaults delete {shlex.quote(tok)} 2>/dev/null || true; }}")

        parts.append("{ killall -9 cfprefsd 2>/dev/null || true; }")
        return kill_cmds, parts, valid_containers

    async def clear_app_data(self, *, pkg: str | None = None) -> bool:
        """Clear all data for the selected app without uninstalling it."""
        target_pkg = pkg or self.package
        if not target_pkg:
            return False

        pid = await self.app_pid() if target_pkg == (self.package or "") else None
        proc_name = (self.proc_name if target_pkg == (self.package or "")
                     else self.executables.get(target_pkg, ""))
        if pid:
            await self.run(f"kill -9 {pid}")
            await asyncio.sleep(0.3)

        bdir = await self.bundle_dir(pkg=target_pkg)
        data_dirs = await self.all_data_dirs(pkg=target_pkg)
        is_sandboxed = bool(
            bdir and re.match(r"^(/private)?/var/containers/Bundle/Application/", bdir)
        )
        if not data_dirs and (not bdir or is_sandboxed):
            self.fail(f"no data container found for {target_pkg}")
            return False
        if data_dirs:
            self.write(f"clear   [b]{escape(target_pkg)}[/] in {len(data_dirs)} container(s)...")
        else:
            self.write(f"clear   [b]{escape(target_pkg)}[/] (system/unboxed app)...")
        target_dirs = list(data_dirs)
        for gdir in await self.app_group_dirs(pkg=target_pkg):
            if gdir not in target_dirs:
                target_dirs.append(gdir)

        kill_cmds, parts, valid_containers = self._clear_app_plan(
            target_pkg, proc_name, bdir, target_dirs,
        )
        if target_dirs and valid_containers == 0:
            self.fail(f"no valid data container found for {target_pkg}")
            return False

        if kill_cmds:
            await self.run(" ; ".join(kill_cmds))
        await self.run("killall -9 cfprefsd 2>/dev/null || true")

        rc, out = await self.run(" && ".join(parts), timeout=120)
        self.data_containers.pop(target_pkg, None)
        if rc == 0:
            self.write(f"[dim]cleared app data for {escape(target_pkg)}")
            return True
        self.fail(f"clear data failed: {out.strip() or 'failed'}")
        return False

    async def wake_app(self) -> None:
        """Bring the app to the front before anything attaches to it.

        iOS suspends an app that is not on screen. It is still in the process
        table, so a pid is found and objection or frida is handed one — and
        then nothing happens at all, because a suspended process runs no code
        to attach to. It came alive the moment the app was opened by hand,
        which read as a hang up until then.

        open(1) on an app that is already up foregrounds it and keeps its
        state, so this is the same call that starts one, and where the phone
        has it there is nothing to say. Where it has not, the app stays off
        screen and the only way through is the phone itself — one line, in the
        log the pane runs underneath rather than over.
        """
        pkg = self.package or ""
        if not await self.launch_app():
            self.write(f"[yellow]open {escape(pkg)} on the phone:"
                       " a suspended app has nothing running to attach to")

    async def launch_app(self) -> bool:
        """Start the app with open(1), as the login user before as root.

        open(1) is uikittools', which the jailbreak package managers ship. It
        asks SpringBoard to launch the app, and SpringBoard is mobile's — so
        asking through sudo is asking from outside the session that owns the
        screen, which is how this came back as a success that launched nothing
        and left objection with no process to attach to. The login user first,
        the way the rest of this class asks for root only where root is what
        is needed; sudo second, for a phone that keeps open where mobile
        cannot reach it.

        And what open said, either way it went — except the one thing it can
        say that is not about this app at all. A phone without uikittools has
        no open to run, and "sh: open: not found" is neither a failure of the
        app nor anything to fix: there is no other way to launch one from
        here, so it comes back as False and the caller asks for the app to be
        opened on the phone instead. See not_there().
        """
        if not (pkg := self.package):
            return False
        target = shlex.quote(pkg)
        rc, out = await self.run(f"open {target}", root=False)
        if rc == 0:
            return True
        # The status as well as the words, the same pair dir_holding reads: a
        # shell that has no open exits 127 whatever it words the message as,
        # and every one of them words it differently.
        if rc == 127 or not_there(out):
            return False
        self.write(f"[yellow]open {escape(pkg)}:"
                   f" {escape(last_line(out)) or f'exited {rc}'}")
        if self.ssh_user == "root" or self.package != pkg:
            return False
        rc, out = await self.run(f"open {target}")
        if rc == 0:
            return True
        if rc != 127 and not not_there(out):
            self.write(f"[yellow]sudo open: {escape(last_line(out)) or f'exited {rc}'}")
        return False


class MOABile(App):
    CSS = """
    #body { height: 1fr; }
    #side { width: 34; min-width: 22; border-right: solid $panel; }
    /* The apps of the active device sit at the foot of the sidebar rather than
       flush under the device rows: the two lists answer different questions,
       and stacked together the second one read as more of the first. The
       ceiling is what keeps a long app list from squeezing the devices off
       the top. */
    #apps {
        dock: bottom;
        height: auto;
        max-height: 60%;
        overflow: hidden;
    }
    /* Past the twelve rows every other list here stops at: the app list is
       the one with hundreds of entries behind it, and the block above already
       caps it at a share of the sidebar. */
    #packages {
        overflow-x: auto;
        overflow-y: auto;
        scrollbar-size-vertical: 1;
        scrollbar-size-horizontal: 1;
    }
    #packages > ListItem {
        width: auto;
        min-width: 100%;
    }
    #packages > ListItem > Label {
        width: auto;
    }
    /* Which device the keys are about. Several panels can be open at once and
       only one of them is listening, so the row for it carries the same accent
       as the border of the panel itself. The weight and the colour and not a
       ground of its own: the list's cursor is already a band of background,
       and a second one beside it reads as two cursors. */
    ListItem { background: transparent; color: $foreground; padding: 0 1; }
    ListItem:hover { background: $panel; color: $foreground; }
    ListItem.-highlight, ListItem.-selected { background: $panel; color: $foreground; }
    ListView:focus > ListItem.-highlight,
    ListView:focus > ListItem.-selected { background: $accent; color: $background; }
    ListView:focus > ListItem.-highlight Label,
    ListView:focus > ListItem.-selected Label { color: $background; text-style: bold; }
    #devices > .-active Label, #packages > .-active Label { color: $accent; text-style: bold; }
    #devices:focus > .-active.-highlight Label,
    #devices:focus > .-active.-selected Label,
    #packages:focus > .-active.-highlight Label,
    #packages:focus > .-active.-selected Label { color: $background; text-style: bold; }
    #panels { width: 1fr; overflow-x: auto; scrollbar-size-horizontal: 1; }
    /* 1fr each, so two devices attached are two panels side by side rather
       than one filling the row. The padding lives on the children: on the
       panel itself it would hold the rule above a running tool a column short
       of each border. */
    .panel { width: 1fr; min-width: 40; border: round $panel; padding: 0; }
    .panel > Static, .panel > RichLog,
    .panel > TerminalPane, .panel > StreamPane { padding: 0 1; }
    .panel:focus, .panel:focus-within { border: round $accent; }
    #empty { width: 1fr; height: 1fr; content-align: center middle; color: $text-muted; }
    .head { background: $panel; color: $text-muted; padding: 0 1; }
    TerminalPane, StreamPane { height: 0; display: none; }
    .running TerminalPane, .running StreamPane {
        display: block; height: 1fr; border-top: solid $accent;
    }
    TerminalPane.-inactive, StreamPane.-inactive { display: none; }
    .running TerminalPane.-hover-divider,
    .running StreamPane.-hover-divider { border-top: heavy $accent; }
    .running TerminalPane.-resizing,
    .running StreamPane.-resizing { border-top: heavy $primary; }
    .tool-tabs { height: 0; display: none; background: $surface; padding: 0 1; }
    .running .tool-tabs { height: 1; display: block; scrollbar-size-horizontal: 0; }
    .stream-filter-bar { height: 1; background: $panel; }
    .stream-filter-icon { width: auto; padding: 0 1 0 0; color: $text-muted; }
    .stream-filter-input {
        width: 1fr; height: 1; border: none; background: transparent; padding: 0;
    }
    .stream-filter-count { width: auto; padding: 0 0 0 1; color: $text-muted; }
    .stream-log { height: 1fr; background: transparent; }
    ToolTab {
        width: auto; height: 1; padding: 0 1; margin-right: 1;
        color: $text-muted; background: $panel;
    }
    ToolTab:hover { color: $foreground; }
    ToolTab.-active { background: $accent; color: $background; text-style: bold; }
    ToolTab.-exited { color: $error; }
    ToolTab.-active.-exited { background: $error; color: $background; text-style: bold; }
    RichLog { height: 1fr; }
    ListView { height: auto; max-height: 12; }
    /* Borderless and one row tall: Textual's Input is three rows by default,
       and the two blank ones read as a gap between the field and whatever it
       filters. $panel and not $boost, here and in the file browser: boost is
       transparent in any theme that names its own panel colour — which both of
       these do — so the field had no ground at all and read as a stray line of
       text. */
    Input { border: none; height: 1; background: $panel; }
    /* The bottom row: a pinned key at each end and the scrolling bar between
       them. dock: none because Footer docks itself to the bottom by default,
       which inside the row would lay it over both. */
    #bar { dock: bottom; height: 1; background: $footer-background; }
    #bar Footer { dock: none; width: 1fr; }
    BarKey { width: auto; height: 1; padding: 0 1; background: $footer-item-background; }
    BarKey:hover { background: $block-hover-background; }
    """

    # The bar has room for a word each; the tooltip is where the whole
    # sentence lives, and it is what hovering a key and the h panel show.
    BINDINGS: ClassVar[list[BindingType]] = [
        Binding("r", "rescan", "rescan", tooltip="look for attached devices again"),
        # show=False for the two pinned to the ends of the bottom row: the
        # bar would otherwise carry a second copy of each. The help panel
        # lists them either way — it hides only Textual's own bindings.
        Binding("b", "panel", "sidebar", show=False,
                tooltip="hide or show the sidebar of devices and apps"),
        Binding("f", "frida_server", "frida",
                tooltip="start frida-server on the device, installing it first, or stop it"),
        Binding("s", "frida_client", "spawn",
                tooltip="run frida against the selected app with arguments you pick"
                        " — spawned, or attached to where it is already running"),
        Binding("o", "objection", "objection",
                tooltip="start the app if needed and explore it with objection"),
        Binding("w", "mirror", "window",
                tooltip="mirror the screen in a window of its own"
                        " — scrcpy on android, ioscpy on ios"),
        Binding("t", "shell", "terminal",
                tooltip="open a shell on the device in this panel — su over adb, or ssh"),
        Binding("l", "log", "log",
                tooltip="stream logcat or the ios syslog into the panel,"
                        " whole or filtered to the app"),
        Binding("slash", "filter_logs", "log filter", key_display="/",
                tooltip="filter log stream by keyword"),
        Binding("f8", "leave_terminal", "leave terminal", show=False,
                tooltip="return keyboard focus from the terminal pane to the panel"),
        Binding("d", "files", "files",
                tooltip="browse the device and the host side by side, and push or pull files"),
        Binding("a", "install", "add",
                tooltip="install an apk or ipa picked off the host"),
        Binding("e", "save_app", "export",
                tooltip="save the selected app's apk or ipa into a host directory you pick"),
        Binding("x", "clear_app_data", "wipe",
                tooltip="clear the selected app's data without uninstalling it"),
        Binding("i", "info", "info",
                tooltip="dump what the device is — build, kernel, storage, network,"
                        " and its root or jailbreak state"),
        Binding("u", "login", "user",
                tooltip="set which account, host and port reach this device over ssh"),
        Binding("p", "frida_purge", "purge",
                tooltip="stop frida-server and delete it from the device, leaving nothing behind"),
        Binding("k", "clean", "clear", tooltip="empty this panel's log"),
        Binding("v", "screenshot", "svg", tooltip="save an SVG of this interface"),
        Binding("m", "theme", "mode", tooltip="switch between the dark and the light mode"),
        Binding("h", "keys", "help", show=False,
                tooltip="show or hide the key and widget help panel"),
        Binding("q", "quit", "quit",
                tooltip="stop everything this app started and exit (q or ctrl+q)"),
    ]
    # A key is the first letter of the word beside it in the bar wherever the
    # letter was free — the bar is where a command is found, and a key standing
    # for nothing in it has to be memorised twice. A few could not have their own
    # letter: b for the sidebar (its bar), v for svg, d for files, x for wipe,
    # slash for log filter, and f8 to leave the terminal. k for clear is the
    # plain convention, the way it clears a line in a shell.
    #
    # The commands across the bar need a wide terminal; a narrower terminal
    # shows the front of the bar and h opens the panel with the rest — which is why
    # h is pinned to the end of the row instead of scrolling with the others it
    # is there to recover. The help panel lists it and b either way: it drops
    # Textual's own bindings and keeps ours, shown in the bar or not.
    # No command palette: every command is a key in the bar below, and a
    # second list of the same commands was one surface too many.
    ENABLE_COMMAND_PALETTE = False

    def __init__(self) -> None:
        super().__init__()
        self.serials: list[str] = []
        # Which device families the installed tools can drive at all, and what
        # each attached serial turned out to be.
        self.ready: list[str] = []
        self.kinds: dict[str, str] = {}
        # Attached, but not answering yet: (serial, what adb calls it).
        self.waiting: list[tuple[str, str]] = []
        self._active: DevicePanel | None = None
        self._ticking = False
        self._refresh_lock = asyncio.Lock()
        self._quitting = False
        # Serials with an open_or_close() in flight: a second toggle of the same
        # row before the first finishes mounting must not race it, while a
        # different device's toggle must not be blocked by it.
        self._toggling: set[str] = set()
        # What the package list is currently showing, and the pending redraw
        # of it: see show_packages().
        self._drawn: tuple = ()
        self._filtering: Timer | None = None
        # Session-wide in-memory history for prompts (nothing written to disk)
        self.frida_history: list[str] = []
        self.objection_history: list[str] = []
        self.filter_history: list[str] = []
        self.frida_version_history: list[str] = []

    def compose(self) -> ComposeResult:
        yield Header()
        with Horizontal(id="body"):
            with Vertical(id="side"):
                # The name where it stays put, with what it stands for: the header
                # carries the name too, but that line is mostly the active panel's
                # serial. It fits the 34 columns the sidebar has, which is why
                # "devices" gives way — the rows under it are the devices, and the
                # empty panel is where "enter toggles" is said at more length.
                yield Static("MOABile · mother of all mobile", classes="head")
                yield NavListView(id="devices")
                # At the foot of the sidebar, not under the devices: the apps
                # belong to whichever device is marked active above, and the
                # gap between the two lists is what says so.
                with Vertical(id="apps"):
                    yield Static("apps", classes="head", id="pkghead")
                    yield Input(placeholder="filter…", id="filter")
                    yield NavListView(id="packages")
            with HorizontalScroll(id="panels"):
                yield Static(id="empty")
        with Horizontal(id="bar"):
            yield self.bar_key("b")
            # compact: the bar is the only list of commands there is, so fitting
            # as many of them on one line as possible is the whole job.
            yield Footer(compact=True)
            yield self.bar_key("h")

    def notify(self, message: str, *, title: str = "",
               severity: SeverityLevel = "information",
               timeout: float | None = None, markup: bool = False) -> None:
        """Every toast in here is plain text, and markup is dropped whatever
        was asked for.

        Half of these messages are device output — what adb said about a
        refused push, what the phone said about sudo — and Textual parses a
        notification as markup by default. One `[/]` in a line off the phone
        was then a MarkupError raised inside the toast's own render, which
        takes the whole app down: no panel to write it to, no way back.

        Overridden here rather than passed at each call because Widget.notify
        forwards its own `markup=True` down to this, so every notification
        raised from a modal came with it on regardless of the default. The
        same reasoning as RichLog(markup=False) and the escape() on every
        Static.update() in here — this was the one surface still parsing it.
        """
        super().notify(message, title=title, severity=severity,
                       timeout=timeout, markup=False)

    def bar_key(self, key: str) -> BarKey:
        """The pinned copy of a key, worded by the binding it stands for."""
        # isinstance: a BINDINGS list is allowed to hold plain tuples, and a
        # tuple has no tooltip to read.
        binding = next(b for b in self.BINDINGS if isinstance(b, Binding) and b.key == key)
        return BarKey(key, binding.description, binding.tooltip, id=f"barkey-{key}")

    def _base_screen(self) -> Screen[Any] | None:
        return self.screen_stack[0] if self.screen_stack else None

    def _focused_widget(self) -> Any:
        try:
            return self.focused
        except (ScreenStackError, AttributeError):
            return None

    def _copy_and_notify(self, text: str, what: str = "selection") -> None:
        self.copy_to_clipboard(text)
        self.notify(f"copied {what} ({len(text)} chars)")

    def _update_barkey_visibility(self) -> None:
        if (base := self._base_screen()) is None:
            return
        focused = base.focused
        hide = isinstance(focused, Input) or (
            isinstance(focused, TerminalPane) and focused.running
        )
        for key_id in ("barkey-b", "barkey-h"):
            with contextlib.suppress(NoMatches):
                base.query_one(f"#{key_id}", BarKey).display = not hide

    def on_descendant_blur(self, _event: events.DescendantBlur) -> None:
        self._update_barkey_visibility()

    def _update_layout_responsiveness(self, size: Size | None = None) -> None:
        if (base := self._base_screen()) is None:
            return
        with contextlib.suppress(NoMatches):
            curr_size = size or self.size
            side = base.query_one("#side", Vertical)
            if curr_size.width < 90:
                side.styles.width = max(24, min(34, int(curr_size.width * 0.35)))
            else:
                side.styles.width = 34
            self._update_package_list_height(curr_size)

    def _update_package_list_height(self, size: Size | None = None) -> None:
        if (base := self._base_screen()) is None:
            return
        with contextlib.suppress(NoMatches):
            lv = base.query_one("#packages", ListView)
            curr_size = size or self.size
            if curr_size.height < 24:
                body_h = max(6, curr_size.height - 2)
                apps_max_h = max(5, int(body_h * 0.6))
                max_pkgs = max(2, apps_max_h - 4)
                lv.styles.max_height = min(12, max_pkgs)
            else:
                lv.styles.max_height = 12

    def on_mount(self) -> None:
        # The one place the capitals survive: paths and the command are all
        # lowercase, and the header is where the name is actually read.
        self.title = "MOABile"
        # Two themes, both readable. The rest are variations on the same two
        # and only make the mode command a list to scroll.
        self.register_theme(DARK)
        self.register_theme(LIGHT)
        for name in list(self.available_themes):
            if name not in KEEP_THEMES:
                self.unregister_theme(name)
        self.theme = KEEP_THEMES[0]
        self._update_layout_responsiveness()
        self.startup()

    def on_resize(self, event: events.Resize) -> None:
        self._update_layout_responsiveness(event.size)

    @work
    async def startup(self) -> None:
        # Only where it fits: the alternative is a logo with its head cut off,
        # in front of the screen that says what is missing.
        if self.size.height >= LOGO_ROWS + 4 and self.size.width >= LOGO_COLS + 4:
            await self.push_screen_wait(LogoScreen())
        # Checking the tools serially blocked the UI for seconds; objection
        # alone takes over a second just to import.
        while True:
            gate = DepsScreen(await self.check_deps())
            answer = await self.push_screen_wait(gate)
            if answer == "quit":
                self.exit()
                return
            if answer == "go":
                # Only the complete families are looked for: half a toolchain
                # finds devices it then cannot do anything with.
                self.ready = gate.ready
                break
        await self.refresh_devices(auto_open=True)
        self.set_interval(3, self.tick)

    async def check_deps(self) -> list[Tool]:
        async def one(tool: Tool) -> Tool:
            if not shutil.which(tool.name):
                return tool
            _, out = await sh(tool.name, tool.flag, timeout=5)
            # The number and nothing else: every one of these answers with its
            # own name, a usage line or a URL around it, and none of that is
            # news on a screen that already lists the names.
            found = re.search(r"\d+(?:\.\d+)+", out)
            if not found:
                # ssh answers --version with "unknown option" and its usage:
                # the number is behind -V, which is its own spelling of it.
                # Left as a fallback rather than a flag of its own, for the
                # tools whose spelling nobody here has had in their hands.
                _, out = await sh(tool.name, "-V", timeout=5)
                found = re.search(r"\d+(?:\.\d+)+", out)
            return tool._replace(version=found.group() if found else "installed", present=True)

        return list(await asyncio.gather(*(one(t) for t in DEPS)))

    # ---------------------------------------------------------------- panels

    @property
    def panels(self) -> list[DevicePanel]:
        if (base := self._base_screen()) is None:
            return []
        return list(base.query(DevicePanel))

    @property
    def active(self) -> DevicePanel | None:
        """Panel that keystrokes and sidebar choices apply to.

        Tracked explicitly rather than derived from focus: the sidebar lives
        outside every panel, so as soon as its list or filter took focus a
        focus-derived lookup fell back to the first panel and applied every
        selection to the wrong device.
        """
        panels = self.panels
        if self._active in panels:
            return self._active
        return panels[0] if panels else None

    def keep_focus_alive(self) -> None:
        """Take the keyboard back from a widget that is no longer mounted.

        A closed or unplugged panel keeps the focus it had, and every key then
        goes to a widget that is not on screen — the app looks dead until you
        click something.
        """
        # is_attached, not is_mounted: a removed widget still answers True to
        # the second one, and every key went on reaching it.
        base = self._base_screen()
        for scr in list(self.screen_stack):
            if (focused := scr.focused) is not None and not focused.is_attached:
                scr.set_focus(self.active if scr is base else None)
        self._update_barkey_visibility()

    def panel(self, serial: str) -> DevicePanel | None:
        return next((p for p in self.panels if p.serial == serial), None)

    def target(self) -> DevicePanel | None:
        """The panel an action applies to, or a visible complaint."""
        if (panel := self.active) is None:
            self.notify("no device panel open · enter on a device", severity="warning")
        return panel

    def on_descendant_focus(self, event: events.DescendantFocus) -> None:
        """Focus anywhere inside a panel makes it active; the sidebar leaves it alone."""
        self._update_barkey_visibility()
        node: object = event.widget
        while node is not None:
            if isinstance(node, DevicePanel):
                if node is not self._active:
                    self._active = node
                    self.sync_sidebar()
                return
            node = getattr(node, "parent", None)

    def tick(self) -> None:
        """Timer callback: hand the polling to a worker and return at once.

        Textual dispatches a node's messages one at a time, so awaiting adb here
        would stall every other message the App has to handle — which is exactly
        how the interface used to seize up after a while.
        """
        self.poll()

    @work(group="poll")
    async def poll(self) -> None:
        # One poll at a time. When adb is slow the timer keeps firing, and the
        # overlapping polls pile up until the interface stops responding.
        if self._ticking:
            return
        self._ticking = True
        try:
            await self.refresh_devices()
            # Concurrently: serial refreshes made each extra device add its own
            # round-trip delay to every tick.
            # return_exceptions: one device failing must not stop the others,
            # but it must still say so — silently dropped it read as a panel
            # that quietly stopped updating, indistinguishable from a dead one.
            panels = self.panels
            results = await asyncio.gather(*(p.refresh_stats() for p in panels),
                                           return_exceptions=True)
            for p, result in zip(panels, results, strict=True):
                if isinstance(result, Exception):
                    p.fail(f"stats: {result}")
        finally:
            self._ticking = False

    def render_device_rows(self) -> None:
        """Redraw the sidebar from known serials. No I/O, so it cannot recurse."""
        if (base := self._base_screen()) is None:
            return
        with contextlib.suppress(NoMatches):
            lv = base.query_one("#devices", ListView)
            index = lv.index
            lv.clear()
            for serial in self.serials:
                panel = self.panel(serial)
                dot = ("●", "green") if panel else ("○", "dim")
                note = panel.summary() if panel else self.kinds.get(serial, "")
                lv.append(ValueItem(serial, Text.assemble(
                    dot, f" {short_serial(serial)}",
                    ("  " + note[:14], "dim") if note else "",
                )))
            for serial, state in self.waiting:
                lv.append(ValueItem(serial, Text.assemble(
                    ("✗", "red"), f" {short_serial(serial)}", (f"  {state}", "red"))))
            if index is not None and index < len(self.serials) + len(self.waiting):
                lv.index = index
            self.mark_active()

    def mark_active(self) -> None:
        """Mark the row of the device and package the keys are about.

        A class on the rows already there, not a redraw: the list is rebuilt
        only when what is attached changes, and rebuilding it every time focus
        moved would drop the cursor back to the top the way the package list
        once did.
        """
        if (base := self._base_screen()) is None:
            return
        panel = self.active
        serial = panel.serial if panel else None
        pkg = panel.package or "" if panel else None
        with contextlib.suppress(NoMatches):
            for row in base.query_one("#devices", ListView).query(ValueItem):
                row.set_class(row.value == serial, "-active")
            for row in base.query_one("#packages", ListView).query(ValueItem):
                row.set_class(row.value == pkg, "-active")

    async def attached(self) -> tuple[dict[str, str], list[tuple[str, str]]]:
        """({serial: family}, [(serial, why it is not usable)]).

        An Android phone whose debugging prompt has not been accepted is listed
        by adb as `unauthorized`, and one still booting as `offline`. Dropping
        those silently is how "nothing is attached" ends up on screen while the
        cable is plainly in. usbmux has no such states — an iPhone that has not
        been trusted is simply listed, and its panel is where that shows up.
        """
        found: dict[str, str] = {}
        waiting: list[tuple[str, str]] = []
        # Together, not one after the other: this runs every three seconds, and
        # usbmux and adb have nothing to say to each other.
        droid, phone = await asyncio.gather(
            sh("adb", "devices") if "android" in self.ready else _nothing(),
            # -l is one udid per line; anything with a space in it is a message.
            sh("idevice_id", "-l") if "ios" in self.ready else _nothing())
        if "android" in self.ready:
            if droid[0] != 0:
                found.update({s: k for s, k in self.kinds.items() if k == "android"})
                waiting.extend(self.waiting)
            else:
                rows = [line.split() for line in droid[1].splitlines() if "\t" in line]
                for row in rows:
                    if len(row) < 2 or not _valid_serial(row[0]):
                        continue
                    if row[1] == "device":
                        found[row[0]] = "android"
                    else:
                        waiting.append((row[0], row[1]))
        if "ios" in self.ready:
            if phone[0] != 0:
                found.update({s: k for s, k in self.kinds.items() if k == "ios"})
            else:
                for ln in phone[1].splitlines():
                    if (s := ln.strip()) and _valid_serial(s):
                        found[s] = "ios"
        return found, waiting

    async def refresh_devices(self, auto_open: bool = False) -> None:
        """Read what is attached, keeping what is there but not usable too."""
        to_open = ""
        async with self._refresh_lock:
            found, waiting = await self.attached()
            serials = list(found)
            stale = [
                p for p in self.panels
                if p.serial not in serials and p.serial not in self._toggling
            ]
            if (serials, waiting) == (self.serials, self.waiting) and not auto_open and not stale:
                return
            self.serials, self.waiting, self.kinds = serials, waiting, found
            for p in stale:                             # drop panels for unplugged devices
                self._toggling.add(p.serial)
                try:
                    await p.shutdown()
                    if self._active is p:
                        self._active = None
                    await p.remove()
                finally:
                    self._toggling.discard(p.serial)
            self.keep_focus_alive()
            # Only on the first pass: otherwise closing the last panel reopens it.
            if auto_open and not self.panels and serials and serials[0] not in self._toggling:
                to_open = serials[0]
            self.render_device_rows()
            # The set of devices decides what the middle and the title say, and
            # with nothing attached nothing else was ever going to call this.
            self.sync_sidebar()
        if to_open and to_open not in self._toggling:
            self._toggling.add(to_open)
            try:
                await self.toggle_panel(to_open)
            finally:
                self._toggling.discard(to_open)

    @work(exclusive=True, group="rescan")
    async def action_rescan(self) -> None:
        """Scan for attached devices and refresh package lists on open panels."""
        # Shares poll()'s own flag: refresh_devices() shuts down and removes a
        # panel for anything unplugged, and the periodic poll running the same
        # call at the same moment raced it into a double remove() on one panel.
        while self._ticking:
            await asyncio.sleep(0.05)
        self._ticking = True
        try:
            await self.refresh_devices()

            async def refresh_one(p: DevicePanel) -> None:
                if isinstance(p, IosPanel):
                    p.said_ok("tunnel-down")
                    if not p.root or p.master_said:
                        p.master_said = False
                        if not p.root:
                            await p.describe()
                        else:
                            await p.refresh_stats()
                await p.load_packages()

            panels = list(self.panels)
            results = await asyncio.gather(
                *(refresh_one(p) for p in panels), return_exceptions=True,
            )
            for p, result in zip(panels, results, strict=True):
                if isinstance(result, Exception):
                    p.fail(f"rescan: {result}")
            self.render_device_rows()
            self.sync_sidebar()
        finally:
            self._ticking = False

    async def toggle_panel(self, serial: str) -> None:
        if state := dict(self.waiting).get(serial):
            self.notify(f"{serial} is {state} — accept the debugging prompt on the device,"
                        " then r", severity="warning")
            return
        if panel := self.panel(serial):
            if panel._shutting_down:
                return
            await panel.shutdown()
            if self._active is panel:
                self._active = None
            await panel.remove()
            self.keep_focus_alive()
        else:
            if serial not in self.kinds or (base := self._base_screen()) is None:
                return
            family = AndroidPanel if self.kinds[serial] == "android" else IosPanel
            panel = family(serial, self)
            with contextlib.suppress(NoMatches):
                await base.query_one("#panels", HorizontalScroll).mount(panel)
            self._active = panel
            panel.focus()
            self.sync_sidebar()
            await panel.load()
        self.sync_sidebar()
        self.render_device_rows()

    def action_panel(self) -> None:
        """Hide the sidebar, handing its columns to the device panels."""
        if (base := self._base_screen()) is None:
            return
        with contextlib.suppress(NoMatches):
            side = base.query_one("#side")
            side.display = not side.display
            if not side.display:
                self.set_focus(self.active)

    # --------------------------------------------------------------- sidebar

    def sync_sidebar(self) -> None:
        """Point the shared package list at whichever panel is active.

        The title bar names it too: with several panels open, which one the
        keys are about is the thing you have to know at a glance.
        """
        panel = self.active
        # Escaped: the header renders this through Static.update(), which
        # parses markup, and a serial is whatever the tool that listed the
        # device said it was. The package needs none — is_package() has
        # already refused anything with a bracket in it.
        self.sub_title = (f"{escape(panel.serial)} · {panel.package or 'no app'}"
                          if panel else "no device")
        # NoMatches: focus can move — and this runs — before the sidebar is
        # mounted, and a crash there would take the app down at startup.
        if (base := self._base_screen()) is None:
            return
        with contextlib.suppress(NoMatches):
            empty = base.query_one("#empty", Static)
            empty.display = not self.panels
            if self.serials:
                empty.update("no panel open\n\nenter on a device in the sidebar,"
                             " or [b]r[/] to scan"
                             f"{HELP_HINT}")
            elif self.waiting:
                stuck = ", ".join(f"{serial} is {state}" for serial, state in self.waiting)
                empty.update(f"{escape(stuck)}\n\naccept the debugging prompt on the device,"
                             f" then [b]r[/]{HELP_HINT}")
            else:
                # A family with a tool missing is not scanned at all, so an
                # iPhone in the cable reads as "nothing attached" unless the
                # startup screen is still remembered.
                out = [f for f in FAMILIES if f not in self.ready]
                why = f"\n\n[dim]{', '.join(out)} not scanned: tools missing[/]" if out else ""
                empty.update(f"no device attached\n\nplug one in,"
                             f" then [b]r[/] to scan again{why}{HELP_HINT}")
            self.refresh_bindings()
            self.show_packages(base.query_one("#filter", Input).value)

    def show_packages(self, needle: str, rows: bool = True) -> None:
        """The package count always, and the rows themselves when they changed.

        Every row is a widget mount — a hundred packages take a fifth of a
        second — so a list that is about to come out identical is left alone.
        That is most calls: picking a package redraws the sidebar, and
        rebuilding under the cursor there sent it back to the top of the list.
        """
        if (base := self._base_screen()) is None:
            return
        panel = self.active
        shown = [p for p in (panel.packages if panel else []) if needle.lower() in p.lower()]
        # The count is the answer to "is my filter too narrow, or is it not
        # installed", which the list alone never gives. It counts every match,
        # not the rows: PACKAGE_ROWS is a ceiling on the drawing, and a head
        # that hid it would read as an app that is not on the device.
        total = len(panel.packages) if panel else 0
        drawing = shown[:PACKAGE_ROWS]
        with contextlib.suppress(NoMatches):
            base.query_one("#pkghead", Static).update(
                f"apps  ·  {len(shown)}/{total}"
                + (f"  ·  {PACKAGE_ROWS} shown" if len(drawing) < len(shown) else "")
                if panel else "apps  ·  no panel"
            )
            drawn = (panel.serial if panel else None, tuple(drawing))
            if not rows or drawn == self._drawn:
                self.mark_active()
                return
            self._drawn = drawn
            lv = base.query_one("#packages", ListView)
            lv.clear()
            # extend, not a loop of append: append mounts one row at a time, and
            # this is one mount for the whole list.
            lv.extend(([ValueItem("", Text("(no app)", "dim"))] if panel else [])
                      + [ValueItem(p, Text(p)) for p in drawing])
            self._update_package_list_height()
            self.mark_active()

    @on(Input.Changed, "#filter")
    def filter_changed(self, event: Input.Changed) -> None:
        """The count at once, the rows a beat later.

        Rebuilding the list costs a mount per row, and doing that on every
        keystroke made the field itself lag behind the typing. The count is
        cheap, so that part stays immediate.
        """
        self.show_packages(event.value, rows=False)
        if self._filtering is not None:
            self._filtering.stop()
        self._filtering = self.set_timer(0.15, lambda: self.show_packages(event.value))

    @on(ListView.Selected, "#devices")
    def device_selected(self, event: ListView.Selected) -> None:
        if isinstance(item := event.item, ValueItem):
            self.open_or_close(item.value)

    @work(group="panel")
    async def open_or_close(self, serial: str) -> None:
        # Per-serial, not exclusive on the group: two different devices toggle
        # independently, only a second toggle of the *same* serial is dropped.
        if serial in self._toggling:
            return
        self._toggling.add(serial)
        try:
            await self.toggle_panel(serial)
        finally:
            self._toggling.discard(serial)

    @on(ListView.Selected, "#packages")
    def package_selected(self, event: ListView.Selected) -> None:
        if isinstance(item := event.item, ValueItem):
            self.choose_package(item.value)

    @work(group="package")
    async def choose_package(self, package: str) -> None:
        if not (panel := self.target()):
            return
        want = package or None
        panel.package = want
        panel.write(f"app [b]{escape(want)}[/]" if want else "[dim]no app selected")
        self.sync_sidebar()
        await panel.package_chosen()
        if panel.package == want:
            await panel.refresh_stats()

    # ------------------------------------------------------ the active device

    @work(group="action")
    async def action_frida_server(self) -> None:
        """Toggle frida-server on the device."""
        if panel := self.target():
            await panel.toggle_frida()

    def _still_attached(self, panel: DevicePanel) -> bool:
        return panel.still_attached

    def _panel_still(self, panel: DevicePanel, pkg: str) -> bool:
        return self._still_attached(panel) and panel.package == pkg

    async def _prompt_tool_args(
        self,
        panel: DevicePanel,
        pkg: str,
        tool: str,
        screen_cls: type[ArgsScreen],
        attr: str,
        placeholder: str,
        history: list[str],
    ) -> list[str] | None:
        prompt = screen_cls(
            f"{tool} arguments for {pkg}", getattr(panel, attr),
            placeholder, panel.script_dir, history=history,
        )
        answer = await self.push_screen_wait(prompt)
        panel.script_dir = prompt.local_dir
        if answer is None or not self._panel_still(panel, pkg):
            return None
        setattr(panel, attr, answer)
        try:
            return shlex.split(answer)
        except ValueError as exc:            # unbalanced quotes in the arguments
            panel.fail(f"bad {tool} arguments: {exc}")
            return None

    @work(group="action")
    async def action_frida_purge(self) -> None:
        """Take frida-server off the device entirely, binary and socket."""
        has_clients = False
        with contextlib.suppress(OSError):
            has_clients = CLIENTS_CACHE.is_dir() and any(CLIENTS_CACHE.iterdir())
        if panel := self.active:
            await panel.purge_frida()
        elif has_clients:
            choice = await self.push_screen_wait(ConfirmScreen(
                "purge local frida clients",
                "delete all cached local client environments",
                "cancel",
            ))
            if choice:
                def _live_extras() -> set[str]:
                    return DevicePanel._active_frida_versions("", self.panels)

                cleaned = await purge_all_client_venvs(_live_extras)
                await DevicePanel.prune_cache("", _live_extras)
                self.notify(f"removed {cleaned} local client environment(s)")
        else:
            self.target()

    @work(group="action")
    async def action_frida_client(self) -> None:
        """Run frida against the selected app: spawned, or attached where it runs.

        The two guards below are spelled out here, in objection and in saving
        an app rather than shared: folding them into one helper cost the type
        narrowing that says panel.package is a string by the time it reaches
        an argument list, and a helper that has to be re-asserted at every
        call site is longer than the lines it saved.

        -f spawns and holds the app until the script is in, which is what a
        root or pinning bypass needs and the only thing this used to do. An app
        that is already up cannot be given that, and spawning it again throws
        away whatever state it is in — the session that was logged in, the
        screen that was reached. So where there is a pid, which of the two it
        is gets asked; enter and escape keep the spawn, which is what this
        always did.

        Attaching is also the only way to instrument an app nobody wants
        restarted, and the way to read what the device log does not carry: the
        unified log's debug and info entries never reach idevicesyslog, and a
        script on the running process sees them where they are made.
        """
        if not (panel := self.target()):
            return
        if not (pkg := panel.package):
            panel.fail(NO_APP)
            return
        # -f, unless the app is up and attaching to it is what was wanted.
        target, label = ["-f", pkg], ""
        # `is not None` rather than truthiness: it says what is meant — there
        # is a pid or there is not — and it is what narrows pid to a string
        # for the argument list below.
        pid = await panel.app_pid()
        if not self._panel_still(panel, pkg):
            return
        if pid is not None:
            attach = await self.push_screen_wait(ConfirmScreen(
                f"frida on {pkg}",
                f"attach to it as it runs, pid {pid}",
                "spawn it again, for a script that has to be in before it starts"))
            if not self._panel_still(panel, pkg):
                return
            if attach:
                # The label, because the command line now says a number: the pane's
                # border is where "which app is this" gets answered.
                target, label = ["-p", pid], f"frida {pkg} (pid {pid})"
        extra = await self._prompt_tool_args(
            panel, pkg, "frida", FridaArgsScreen, "frida_args",
            "--codeshare user/script  -l script.js  -l /path/other.js",
            self.frida_history,
        )
        if extra is None:
            return
        if not await panel.ensure_frida() or not self._panel_still(panel, pkg):
            return
        if target[0] == "-p":            # attaching, so the app has to be awake
            await panel.wake_app()
            if not self._panel_still(panel, pkg):
                return
        frida_cmd = await panel.get_frida_cmd()
        if self._panel_still(panel, pkg):
            panel.start_tool([frida_cmd, "-D", panel.serial, *target, *extra], label)

    @work(group="action")
    async def action_objection(self) -> None:
        """objection attaches to a *running* process through frida-server.

        `-n` and `start`, not `-g` and `explore`: upstream hid the gadget
        option and the explore command, both of which now print a deprecation
        notice and will go.

        Given a pid rather than the bundle id, which is the difference between
        this working on an iPhone and not. objection resolves `-n` in three
        steps — an integer pid, then a process name, then frida's application
        list — and on iOS only the first is dependable: a process there is
        named after the executable inside the bundle and not after the bundle
        id, and the application list carries a pid only for an app frida is
        already holding, which is why this used to work only after the frida
        client had spawned the app once and exited 1 otherwise. The pid is
        already in hand from the process table, so it is what goes.

        frida-server and a running app both have to be there first: without
        either, objection exits with "unable to find the target application"
        and says nothing about which of the two was missing. And on iOS
        running is not enough — see IosPanel.wake_app.
        """
        if not (panel := self.target()):
            return
        if not (pkg := panel.package):
            panel.fail(NO_APP)
            return
        extra = await self._prompt_tool_args(
            panel, pkg, "objection", ObjectionArgsScreen, "objection_args",
            '--startup-command "android sslpinning disable"  --startup-script script.js',
            self.objection_history,
        )
        if extra is None:
            return
        frida_ok = await panel.ensure_frida()
        if not self._panel_still(panel, pkg):
            return
        if not frida_ok:
            panel.fail("objection needs frida-server on the device")
            return
        pid = await panel.app_pid()
        if not self._panel_still(panel, pkg):
            return
        if pid:
            # Running already, which on iOS is not the same as running now.
            await panel.wake_app()
        else:
            panel.write(f"starting {pkg}…")
            launched = await panel.launch_app()
            if not self._panel_still(panel, pkg):
                return
            if not launched:
                # Nothing here can start it: no launcher activity on android,
                # no open(1) on the phone. Said now rather than after ten
                # seconds of watching a process table that will not change.
                panel.fail(f"{pkg} cannot be started from here —"
                           " open it on the device, then press o again")
                return
            # Ten seconds, not five: a cold start on an older phone takes
            # longer than that, and waiting costs nothing next to giving up on
            # an app that was on its way.
            for _ in range(20):
                await asyncio.sleep(0.5)
                if not self._panel_still(panel, pkg):
                    return
                if pid := await panel.app_pid():
                    break
            else:
                if not self._panel_still(panel, pkg):
                    return
                # What is left once the launch itself was accepted: a locked
                # screen, or an app that goes straight back down again.
                panel.fail(f"{pkg} would not start — unlock the device,"
                           " start it there, then press o again")
                return
        if not self._panel_still(panel, pkg):
            return
        # The label, because the command line now says a number: the pane's
        # border is where "which app is this" gets answered.
        objection_cmd = await panel.get_objection_cmd()
        if self._panel_still(panel, pkg):
            panel.start_tool([objection_cmd, "-S", panel.serial, "-n", pid, "start", *extra],
                             f"objection {pkg} (pid {pid})")

    def _panel_index(self, panel: DevicePanel) -> int:
        with contextlib.suppress(Exception):
            if panel in self.panels:
                return self.panels.index(panel)
        return 0

    def _spawn_mirror(self, panel: DevicePanel) -> bool:
        """Spawn the external screen mirroring process."""
        panel._mirror_err.clear()
        i = self._panel_index(panel)
        try:
            proc = subprocess.Popen(
                panel.mirror_argv(i), stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, start_new_session=True,
            )
        except OSError as exc:      # on PATH but not runnable: a bad shebang, no fork
            panel.fail(f"{panel.mirror_tool}: {exc.strerror or exc}")
            return False
        panel.mirror = proc
        drainer = threading.Thread(
            target=_drain_pipe_lines, args=(proc.stderr, panel._mirror_err), daemon=True,
        )
        drainer.start()
        panel._mirror_drainer = drainer
        panel.write(f"{panel.mirror_tool} window {i + 1} (pid {proc.pid})")
        if panel.mirror_tool == "ioscpy":
            panel.write(
                "[dim]tip: tap the iPhone screen once physically to enable mouse control[/]"
            )
        return True

    async def _mirror_worker(self, panel: DevicePanel) -> None:
        """Async worker to verify prerequisites, start mirroring, and catch early exits."""
        if panel._mirror_starting:
            return
        panel._mirror_starting = True
        try:
            ready, err = await panel.mirror_ready()
            if not self._still_attached(panel):
                return
            if not ready:
                panel.fail(f"{panel.mirror_tool}: {err}")
                if panel.mirror_tool == "ioscpy":
                    panel.write("[bold yellow]To enable screen mirroring on iOS:[/]")
                    panel.write(
                        "  1. In Sileo or Zebra, add: "
                        "[b]https://lautarovculic.github.io/ioscpy-repo/[/]"
                    )
                    panel.write("  2. Install the package [b]'ioscpy'[/] (com.ioscpy.device)")
                    panel.write("  3. Respring the device, then press [b]w[/] again")
                return
            if not self._spawn_mirror(panel):
                return
            proc = panel.mirror
            # Check if the process exited immediately (e.g. handshake or connection failure)
            await asyncio.sleep(0.4)
            if panel.mirror is proc and proc is not None and proc.poll() is not None:
                code = proc.returncode
                panel.mirror = None
                if (drainer := panel._mirror_drainer) is not None:
                    await asyncio.to_thread(drainer.join, 0.2)
                    panel._mirror_drainer = None
                err_detail = panel._mirror_err[-1] if panel._mirror_err else ""
                panel.fail(f"{panel.mirror_tool} exited immediately (exit code {code})")
                if err_detail:
                    panel.write(f"[dim]{panel.mirror_tool}: {escape(err_detail)}[/]")
                if panel.mirror_tool == "ioscpy":
                    panel.write(
                        "[dim]Ensure the ioscpy tweak is installed and the device was resprung[/]"
                    )
        finally:
            panel._mirror_starting = False

    def action_mirror(self) -> None:
        """Toggle the external window that mirrors this device's screen."""
        if not (panel := self.target()):
            return
        if panel.mirror and panel.mirror.poll() is None:
            proc = panel.mirror
            panel.mirror = None
            panel._mirror_drainer = None
            panel._mirror_err.clear()
            if self.is_running:
                self.run_worker(lambda: _reap_force(proc), thread=True, group="reap")
            else:
                _reap_force(proc)
            panel.write(f"[dim]{panel.mirror_tool} closed")
            return
        if panel._mirror_starting:
            return
        if not shutil.which(panel.mirror_tool):
            panel.fail(f"{panel.mirror_tool} is not installed")
            return
        if self.is_running:
            self.run_worker(self._mirror_worker(panel), group="action")
        else:
            self._spawn_mirror(panel)

    @work(group="action")
    async def action_shell(self) -> None:
        """A shell on the device, in the panel's pty — adb, or ssh.

        A worker rather than a plain handler: the iOS side has to have its
        tunnel up before ssh is spawned, and that is a call to iproxy.
        """
        if not (panel := self.target()):
            return
        argv, label = await panel.shell_argv()
        if argv and self._still_attached(panel):
            panel.start_tool(argv, label)

    @work(group="action")
    async def action_log(self) -> None:
        """Toggle this device's log stream: logcat, or the iOS syslog."""
        if not (panel := self.target()):
            return
        if panel.stop_stream(panel.log_stream):
            return
        if panel._log_busy or panel.log_stream in panel.starting:
            return
        panel._log_busy = True
        try:
            pkg = panel.package
            # A pid is the whole filter, on both families, so an app that is not
            # running has none — and being asked "only this app?" there offered a
            # narrowing that could not be applied and quietly gave back the whole
            # device anyway. Asked only where there is something to answer with.
            pid = await panel.app_pid() if pkg else None
            if not self._still_attached(panel) or panel.package != pkg:
                return
            if pid:
                # Whole device or one app: both are wanted, and which one is not
                # something to guess — a filter is invisible once it scrolls.
                if await self.push_screen_wait(ConfirmScreen(
                        f"{panel.log_stream} on {panel.serial}",
                        f"only {pkg}, pid {pid}",
                        "everything on the device")):
                    # A pid is the precise way to name a process and the
                    # perishable one: the app restarting gets a new one, the
                    # filter then matches nothing at all, and a log gone quiet for
                    # that reason is worth knowing in advance of it happening.
                    panel.write(f"[dim]filtering on pid [b]{pid}[/] — an app that restarts"
                                " gets a new one, so l twice to follow it[/]")
                else:
                    pid = None
            elif pkg:
                # Not installed is the one thing the app list knows for certain.
                # No pid is every other case at once — the app is down, or the
                # phone could not be asked because ssh is not up — and picking one
                # of those to print would be a guess wearing a fact's clothes.
                why = (f"{pkg} is not installed on this device"
                       if pkg not in panel.packages else f"no pid for {pkg}")
                panel.write(f"[dim]{escape(why)}: the {panel.log_stream} is the whole device[/]")
            if not self._still_attached(panel) or panel.package != pkg:
                return
            # log_keep is what the tool could not be asked for: see log_command.
            argv = await panel.log_command(pid or "")
            if not self._still_attached(panel) or panel.package != pkg:
                return
            label = f"{panel.log_stream} · {pkg} (pid {pid})" if pid else panel.log_stream
            panel.start_stream(panel.log_stream, *argv, keep=panel.log_keep, label=label)
        finally:
            panel._log_busy = False

    def action_filter_logs(self) -> None:
        """Focus the log filter bar in the active device's log stream pane."""
        if not (panel := self.target()):
            return
        if not (pane := panel.active_stream_pane()):
            self.notify("no log stream open — press l first", severity="warning")
            return
        if panel.active_pane is not pane:
            panel.select_pane(pane)
        pane.focus_filter()

    def action_leave_terminal(self) -> None:
        """Return keyboard focus from the terminal pane to the panel."""
        if isinstance(self.focused, TerminalPane):
            self.focused.action_leave_terminal()

    def action_files(self) -> None:
        """Browse the device and push or pull files."""
        if panel := self.target():
            self.push_screen(FilesScreen(panel))

    @work(group="action")
    async def action_install(self) -> None:
        """Install an apk or an ipa picked off the host, in the browser `-l` uses."""
        if not (panel := self.target()):
            return
        picker = ScriptScreen(panel.local_dir, panel.installs)
        path = await self.push_screen_wait(picker)
        panel.local_dir = picker.side.path       # the browser reopens where it was
        if not path or not self._still_attached(panel):
            return
        if not await self.push_screen_wait(ConfirmScreen(
                f"install {path}", f"install it on {panel.serial}", "cancel")):
            return
        if not self._still_attached(panel):
            return
        rc, out = await panel.install(path)
        if not self._still_attached(panel):
            return
        if rc != 0:
            panel.fail(out)
            return
        panel.write(escape(out))
        # It is installable and now installed: the sidebar has to list it.
        await panel.load_packages()
        self.sync_sidebar()

    @work(group="action")
    async def action_save_app(self) -> None:
        """Save the selected app off the device: the apk files, or a repacked ipa."""
        if not (panel := self.target()):
            return
        if not (pkg := panel.package):
            panel.fail(NO_APP)
            return
        picker = ScriptScreen(panel.local_dir, panel.installs, pick_dir=True)
        dest = await self.push_screen_wait(picker)
        panel.local_dir = picker.side.path
        if not dest or not self._still_attached(panel):
            return
        existing = await panel.existing_exports(dest, pkg=pkg)
        if not self._still_attached(panel):
            return
        names = ", ".join(f.name for f in existing)
        if existing and not await self.push_screen_wait(ConfirmScreen(
            f"overwrite {names} in {dest}?", "overwrite", "cancel",
        )):
            panel.write("[dim]export cancelled — existing file not overwritten")
            return
        if self._still_attached(panel):
            await panel.save_app(dest, pkg=pkg)

    @work(group="action")
    async def action_clear_app_data(self) -> None:
        """Clear all data for the selected app without uninstalling it."""
        if not (panel := self.target()):
            return
        if not (pkg := panel.package):
            panel.fail(NO_APP)
            return
        if not await self.push_screen_wait(ConfirmScreen(
                f"clear data for {pkg} on {panel.serial}?",
                "wipe all app data and cache (keep app installed)",
                "cancel")):
            return
        if self._still_attached(panel):
            await panel.clear_app_data(pkg=pkg)

    @work(group="action")
    async def action_info(self) -> None:
        if panel := self.target():
            await panel.system_info()

    @work(group="action")
    async def action_login(self) -> None:
        """Set the credentials this device is reached with, where it needs any."""
        if panel := self.target():
            await panel.set_login()

    def _clipboard_via(self, cmd: list[str], text: str) -> None:
        """Run a clipboard helper with input on stdin, never hanging the app.

        Off the event loop, in a worker thread: a helper that blocks (a
        headless X11 with no clipboard manager running is the usual way
        xclip/xsel do) used to freeze the whole UI — every panel, all input —
        for as long as it took to give up, timeout included.
        """
        with contextlib.suppress(Exception):
            subprocess.run(
                cmd, input=text.encode("utf-8"),
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                start_new_session=True, timeout=2, check=False,
            )

    def copy_to_clipboard(self, text: str) -> None:
        """Copy text to clipboard via OSC 52, pbcopy (macOS), or Linux clipboard tools."""
        super().copy_to_clipboard(text)
        if sys.platform == "darwin":
            cmd = ["pbcopy"]
        elif os.environ.get("WAYLAND_DISPLAY") and shutil.which("wl-copy"):
            cmd = ["wl-copy"]
        elif os.environ.get("DISPLAY") and shutil.which("xclip"):
            cmd = ["xclip", "-selection", "clipboard"]
        elif os.environ.get("DISPLAY") and shutil.which("xsel"):
            cmd = ["xsel", "--clipboard", "--input"]
        else:
            return
        # copy_to_clipboard is Textual's own sync override, called from key
        # handlers — it cannot await, so the blocking helper above goes to a
        # thread instead of running straight on the event loop.
        self.run_worker(
            lambda: self._clipboard_via(cmd, text),
            thread=True, group="clipboard", exclusive=True,
        )

    @staticmethod
    def _stream_pane_for(widget: Any) -> StreamPane | None:
        node: object = widget
        while node is not None:
            if isinstance(node, StreamPane):
                return node
            node = getattr(node, "parent", None)
        return None

    def action_clean(self) -> None:
        """Empty the active log stream pane or the device panel log."""
        if (sp := self._stream_pane_for(self._focused_widget())) is not None:
            sp.clear()
        elif panel := self.target():
            if (lp := panel._main_log()) is not None:
                lp.clear()
            panel.log_history.clear()

    # ----------------------------------------------------------- this interface

    def action_screenshot(self) -> None:  # type: ignore[override]
        """An SVG of the interface, after a beat so the key press has settled."""
        self.set_timer(0.1, self.deliver_screenshot)

    @on(events.DeliveryComplete)
    def _on_delivery_complete(self, event: events.DeliveryComplete) -> None:
        """Handle a successfully delivered screenshot without markup glitches."""
        event.prevent_default()
        event.stop()
        if event.name == "screenshot":
            if event.path is None:
                self.notify("Saved screenshot", title="Screenshot")
            else:
                self.notify(f"Saved screenshot to {event.path}", title="Screenshot")

    def action_theme(self) -> None:
        dark, light = KEEP_THEMES
        self.theme = light if self.theme == dark else dark

    def action_keys(self) -> None:
        """Textual's key and widget help panel, on and off."""
        if self.screen.query("HelpPanel"):
            self.action_hide_help_panel()
        else:
            self.action_show_help_panel()

    def check_action(self, action: str, parameters: tuple[object, ...]) -> bool | None:
        focused = self._focused_widget()
        if isinstance(focused, Input):
            return False
        if isinstance(focused, TerminalPane) and focused.running:
            return action in ("leave_terminal",)
        if action == "filter_logs":
            return bool((panel := self.active) and panel.active_stream_pane())
        return super().check_action(action, parameters)

    @on(events.TextSelected)
    def on_text_selected(self, _event: events.TextSelected) -> None:
        """Copy-on-select across all widgets supporting Textual selection."""
        if (text := self.screen.get_selected_text()):
            self._copy_and_notify(text)

    def on_key(self, event: events.Key) -> None:
        focused = self._focused_widget()
        if isinstance(focused, Input):
            return
        key = event.key.lower()
        if key not in ("ctrl+c", "ctrl+shift+c", "shift+ctrl+c", "escape"):
            return
        base = self._base_screen()
        panel = self.active if (base is not None and self.screen is base) else None
        if key != "escape":
            if panel:
                active = panel.active_pane
                if (isinstance(active, TerminalPane) and active.running
                        and active.has_selection and (text := active.get_selected_text())):
                    self._copy_and_notify(text)
                    event.stop()
                    event.prevent_default()
                    return
                for lp in panel.query(LogPane):
                    sp = self._stream_pane_for(lp)
                    if sp is not None and sp.has_class("-inactive"):
                        continue
                    if lp.has_selection and (text := lp.get_selected_text()):
                        self._copy_and_notify(text)
                        event.stop()
                        event.prevent_default()
                        return
            if base is not None and (sel := self.screen.get_selected_text()):
                self._copy_and_notify(sel)
                event.stop()
                event.prevent_default()
            elif key != "ctrl+c" and panel:
                if (sp := self._stream_pane_for(focused)) is not None:
                    with contextlib.suppress(NoMatches):
                        if stream_txt := "\n".join(
                            ln.text.rstrip() for ln in sp.log_view.lines
                        ):
                            self._copy_and_notify(stream_txt, "log stream")
                            event.stop()
                            event.prevent_default()
                            return
                if log_txt := "\n".join(panel.log_history):
                    self._copy_and_notify(log_txt, "panel log")
                    event.stop()
                    event.prevent_default()
        elif key == "escape":
            cleared = False
            if panel:
                active = panel.active_pane
                if isinstance(active, TerminalPane) and active.running and active.has_selection:
                    active.clear_selection()
                    cleared = True
                for lp in panel.query(LogPane):
                    if lp.has_selection:
                        lp.clear_selection()
                        cleared = True
            if base is not None and self.screen.get_selected_text():
                self.screen.clear_selection()
                cleared = True
            if cleared:
                event.stop()
                event.prevent_default()

    @work(group="quit")
    async def action_quit(self) -> None:  # type: ignore[override]
        """Ask first, and name what is running: a panel can be holding a frida
        session, a log stream and a mirroring window, and q is next to every
        other key.
        """
        if self._quitting:
            return
        self._quitting = True
        cancelled = True
        try:
            busy = [what for what, on in (
                ("a tool", any(isinstance(t, TerminalPane) and t.running and t.exited is None
                               for p in self.panels for t in p.panes)),
                ("a log", any(p.streams for p in self.panels)),
                ("a mirror", any(p.mirror and p.mirror.poll() is None for p in self.panels)),
            ) if on]
            leaving = f"stop {' and '.join(busy)}, then exit" if busy else "exit"
            if not await self.push_screen_wait(ConfirmScreen("quit moabile", leaving, "stay")):
                return
            cancelled = False
            await asyncio.gather(*(p.shutdown() for p in self.panels), return_exceptions=True)
            await self._await_reapers()
            self.exit()
        finally:
            if cancelled:
                self._quitting = False

    async def _await_reapers(self) -> None:
        await asyncio.gather(
            *(w.wait() for w in list(self.workers) if w.group == "reap"),
            return_exceptions=True,
        )

    async def on_unmount(self) -> None:
        if self._filtering is not None:
            self._filtering.stop()
        await self._await_reapers()


def main(argv: list[str] | None = None) -> int:
    """The command line, which is a door and not a dashboard.

    A program that swallows arguments it does not understand and then paints
    the screen leaves you wondering which of the two you got wrong, so an
    argument it has no use for is an error with the usage under it.
    """
    if argv is None:
        argv = sys.argv[1:]
    if argv in (["-h"], ["--help"]):
        print(USAGE)
    elif argv in (["-V"], ["--version"]):
        print(f"moabile {VERSION}")
    elif argv:
        print(f"moabile takes no arguments: {shlex.join(argv)}\n\n{USAGE}", file=sys.stderr)
        return 2
    else:
        MOABile().run()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
