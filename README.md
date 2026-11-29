# MOABile — mother of all mobile

[![PyPI](https://img.shields.io/pypi/v/moabile.svg)](https://pypi.org/project/moabile/)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://github.com/bertifrancesco/MOABile/blob/main/LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg)](https://www.python.org/downloads/)
![Platform](https://img.shields.io/badge/platform-Android%20%7C%20iOS-brightgreen.svg)
![Tested on: Kali Linux](https://img.shields.io/badge/tested%20on-Kali%20Linux-557C94.svg?logo=kalilinux&logoColor=white)
![Coverage](https://img.shields.io/badge/coverage-100%25-brightgreen.svg)

A multi-device terminal UI for mobile app testing.
Android over `adb`, jailbroken iOS over usbmux and ssh, both at the same time,
each attached device in its own panel.

![MOABile Multi-Device Interface](https://raw.githubusercontent.com/bertifrancesco/MOABile/main/assets/screenshot_devices.svg)

<p align="center">
  <img src="https://raw.githubusercontent.com/bertifrancesco/MOABile/main/assets/screenshot_splash.svg" width="49%" alt="MOABile Splashscreen" />
  <img src="https://raw.githubusercontent.com/bertifrancesco/MOABile/main/assets/screenshot_filemanager.svg" width="49%" alt="Dual-Pane File Manager" />
</p>

It does not reimplement the toolchain: it drives `adb`, `scrcpy`,
libimobiledevice, `iproxy`, `ioscpy`, `frida`, `objection`, `curl` and `xz`,
which have to be on `PATH` already. The startup screen reports what is missing
and which of the two device families that leaves usable — an Android-only
machine never needs libimobiledevice installed to get past it.

An iPhone is reached with libimobiledevice for everything that needs no
cooperation from the phone (device info, syslog, installing an ipa) and with ssh
down an `iproxy` tunnel for a shell, the filesystem and frida-server. For SSH
features on jailbroken iOS, the phone must have `OpenSSH` installed (available in
standard repositories via Sileo, Zebra, or Cydia) with `sshd` listening on port 22.
The ssh password is asked for once and kept in memory. No key is ever installed on the
phone: that would be a file of ours left behind on someone else's device.

Nothing is assumed to be installed on the phone either. Jailbreaks ship
different halves of a userland, so where a tool the panel asks for is not there
it says so once and falls back — the address row reads `usb` for a phone on the
end of a cable with nothing on the network, because that is what there is to
say: usbmux carries no address, and lockdownd hands out the wifi MAC and never
the lease. What the phone *does* have is found, though: every command carries
the `PATH` a non-interactive ssh leaves out — `/usr/sbin`, and everything a
rootless jailbreak keeps under `/var/jb` — inside `sudo` as well as outside it,
so `grep` and `open` are not reported missing on a phone that has them.

## Installation & Run

### Recommended: `uv` (Fastest & Isolated CLI)

Run directly on the fly without permanent installation:

```bash
uvx moabile
```

Or install globally in an isolated environment:

```bash
uv tool install moabile

# Run
moabile

# Upgrade
uv tool upgrade moabile
```

### Alternative: `pipx` (Isolated CLI)

```bash
# Install globally in an isolated environment
pipx install moabile

# Run
moabile

# Or run directly on the fly without permanent installation:
pipx run moabile

# Upgrade
pipx upgrade moabile
```

### Via `pip` (or `uv pip`)

```bash
# With uv
uv pip install moabile

# With pip
pip install moabile

# Run
moabile
```

### From Source

Clone the repository and install requirements:

```bash
# With uv (fast & isolated)
uv venv
uv pip install -r requirements.txt
python3 moabile.py

# Or with python venv & pip
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
python3 moabile.py
```

Python 3.10 or newer, with Textual 6.11 or newer and pyte 0.8.0 or newer — the
floor `requirements.txt` names, and the oldest releases the suite passes on.
Linux and macOS: it needs a real pty, so it does not run on Windows outside WSL.

Tested and fully verified on **Kali Linux** (`x86_64`).

No arguments and no options — `--help` and `-V` / `--version` say as much as there is to say,
and everything else is a key inside.

## Tools it drives

The startup screen checks for these and reports each one's version. Nothing here
is installed for you — which package manager your machine has, and what it calls
a package, is your business.

| Tool | For | Family | From |
|---|---|---|---|
| `frida` | instrumentation, and its version | both | frida-tools |
| `objection` | exploration REPL | both | |
| `curl` | fetch frida-server and codeshare | both | |
| `xz` | unpack frida-server | both | XZ Utils |
| `adb` | device control | android | android platform-tools |
| `scrcpy` | screen mirroring | android | |
| `idevice_id` | device discovery, info and syslog | ios | libimobiledevice |
| `ideviceinstaller` | ipa install and app list | ios | |
| `iproxy` | ssh tunnel over usb | ios | libusbmuxd |
| `ssh` | shell, filesystem and frida-server | ios | OpenSSH |
| `ioscpy` | screen mirroring | ios | [lautarovculic/ioscpy](https://github.com/lautarovculic/ioscpy) |

Either family works on its own. Both missing, or a core tool missing, and the
gate does not let you through — there would be nothing past it to do.

## Keys

| | | | |
|---|---|---|---|
| `r` | **r**escan for devices | `i` | device **i**nfo dump |
| `b` | the side**b**ar, on and off | `u` | ssh **u**ser for this device |
| `f` | **f**rida-server, on and off | `p` | **p**urge frida (device & client venvs) |
| `s` | **s**pawn the app under frida, or attach | `k` | clear this panel's log |
| `o` | explore the app with **o**bjection | `/` | focus log filter in active log pane |
| `w` | mirror the screen in a **w**indow | `x` | wipe app data (without uninstall) |
| `t` | **t**erminal on the device | `v` | save an s**v**g of the interface |
| `l` | stream the device **l**og | `m` | dark/light **m**ode |
| `d` | files: browse host ↔ device | `h` | **h**elp: keys and widgets |
| `a` | **a**dd an app: install an apk or ipa | `f8` | return focus from tool pane |
| `e` | **e**xport the app's apk/ipa | `q`, `ctrl+q` | **q**uit |

`x` clears the selected app's user data, cache, and preferences without uninstalling it (`pm clear`
on Android; on iOS it wipes the application data container, associated App Groups, and resets
`NSUserDefaults` by purging `cfprefsd`, recreating clean directories with proper ownership).

`w` mirrors the screen in an external window (`scrcpy` on Android, `ioscpy` on iOS). On iOS,
screen mirroring requires the `ioscpy` server tweak (`com.ioscpy.device`) from
`https://lautarovculic.github.io/ioscpy-repo/` installed on the device. Note that iOS requires
at least one initial physical tap on the iPhone touchscreen after connecting or respringing
before mouse click and drag events can be injected by `ioscpy`.

`s` spawns the app under frida, which is what a script that has to be in
place before the app starts needs. Where the app is already running it offers
to attach to it instead — the app keeps whatever state it is in, and a script
on the running process sees what the device log does not carry: the unified
log's debug and info entries never reach `idevicesyslog`. Enter and escape keep
the spawn. `f` toggles frida-server, offering to match the host client, keep
what is installed, or install a specific custom version.

MOABile supports multiple concurrent Frida client versions: each panel tracks its
own target Frida version and automatically manages matching client virtual environments
using `uv` (or `venv`) under `~/.cache/moabile/clients/`. This allows using Frida 17 on Android
and Frida 16 on iOS within the same session. `p` purges frida-server and can wipe all cached
client environments.

On Android, MOABile automatically detects Google Play system updates to `com.google.android.art`
that break Frida (issues [frida/frida#2958](https://github.com/frida/frida/issues/2958) and
[frida/frida#3639](https://github.com/frida/frida/issues/3639)), alerting the user and offering
to uninstall the update and reboot.

An app that is off screen is suspended on iOS, and attaching to a suspended
process is a prompt that never arrives — so `s` and `o` bring the app to the
front first, with `open` on the phone. A jailbreak that has no `open` is asked
to do it by hand rather than left looking stuck, and `o` says so at once
instead of watching a process table that is not going to change. Android needs
none of this: a process there runs whether it is on screen or not.

`o` prompts for optional startup parameters (such as
`--startup-command "android sslpinning disable"`), with `Ctrl+O` opening an interactive file
picker to select a local `--startup-script`. Parameters are validated and remembered per device
panel.

Both the Frida (`s`) and Objection (`o`) argument prompts support **Saved Argument Presets**:
- **`Ctrl+S` Save Preset**: Saves the current argument line under a name (for example, a combined
  `-l bypass-secure-flag.js -l root-bypass.js --codeshare akabe1/ssl-pinning` group).
- **`Ctrl+P` Preset Picker**: Opens the saved presets for the active tool (`frida` or `objection`):
  `Enter` replaces the input with the selected preset, `a` appends it to combine presets, `d`
  deletes a preset after confirmation, and `Esc` / `q` closes the picker.
- **Opt-In Storage**: Presets live in `$XDG_CONFIG_HOME/moabile/presets.json`
  (`~/.config/moabile/presets.json`), created only when you explicitly save a preset and removed
  automatically when the last preset is deleted.

Text selection and clipboard integration are available across all panels:
- **Copy on Select Everywhere**: Dragging the mouse highlights text and immediately copies
  it to the system clipboard upon release with a toast confirmation — across device command
  and event logs, and terminal sessions.
- **Multi-Pane Tabbed Tools & Logs (`t`, `s`, `o`, `l`)**: Open multiple concurrent panes per
  device (Frida, Objection, shells, and live `logcat`/`syslog` streams). Switch between active
  tabs via the clickable bottom tab selector or `F6` / `F7`, and close individual tabs via `×`
  or middle-click.
- **Resizable Bottom Pane (`t`, `s`, `o`, `l`)**: Drag the horizontal divider bar above an active
  tool or log pane up or down to adjust its height relative to the top command log (opens at 50%).
- **Interactive Terminal Scrolling (`t`, `s`, `o`)**: Scroll through terminal history with the
  mouse wheel or `Shift+PageUp`, `Shift+PageDown`, `Shift+Home`, and `Shift+End`. Any keypress
  instantly snaps the viewport back to the active prompt.
- **Smart Copy & Paste**: `Ctrl+C` copies selected text when a selection is active, or sends
  `SIGINT` (`\x03`) to the process in terminal panes. `Ctrl+Shift+C` / `Shift+Ctrl+C` copies
  active selection or screen/log content. In terminal panes, native bracketed paste
  (`Shift+Ctrl+V`, `Cmd+V`, or middle-click) sends clipboard text directly into the running
  session.

Modal prompts (Frida arguments `s`, Objection startup parameters `o`, log keyword filters `/`,
and custom Frida version installs) support terminal-style Readline command history:
- **`↑` / `↓` Navigation**: Cycle backwards and forwards through session command history.
- **Draft Preservation**: Typing partial input and pressing `↑` saves the draft in progress;
  navigating `↓` back down restores the typed draft intact.
- **Automatic Deduplication**: Repeating an earlier command moves it to the front without
  duplicates.
- **Strictly In-Memory**: Preserves the "Nothing is left behind" guarantee — history lives
  only in RAM for the running session and is never written to disk. Passwords (`secret=True`)
  are strictly excluded from history.

The device log, `l`, opens in its own tabbed pane pinned to the app's pid rather than its name:
`logcat` is asked for `--pid`, and on iOS `idevicesyslog` has no pid filter at all — its
`-p` matches process *names*, and a process merely named something similar
comes with it — so the pid is applied here, on the bracket every syslog line
carries after the process name. Which is why the whole-device-or-one-app
question comes up only while the app is running: with no pid there is no
filter to be had, so the stream is the whole device and the panel says why.
The log pane includes an inline live `/` filter bar (re-filtering already-buffered lines in real
time with `↑`/`↓` history and match counts, shown in the key bar when a log stream pane is
open). Mouse selection across both device and stream logs highlights and immediately copies the
selected text to the clipboard, with drag auto-scroll allowing selection across the full buffer.

Inside the file browser (`d`): `p` push host → device, `l` pull device → host, `a`
jumps to the app's own data directory and `h` back to where the device side
opened (`/sdcard` or `/var/mobile`), `n` rename, `d` delete, `←`/`→` switch
side, `backspace` up, `r` reload, `esc` close, and `enter` opens a directory or
transfers the file under the cursor.

Every panel keeps its own selected app and frida arguments, so multiple devices
can be worked in parallel without crossing over. The sidebar highlights the active
device at the top, and lists its installed packages at the bottom.

## Nothing is left behind

Not a design goal that happened to fall out — the point. Nothing of an engagement is written
to disk between runs: no command history, no selected app, no ssh account, no device list.
What you were looking at is a record of the work, and this is a tool for leaving none of that.
The only disk state outside runtime is strictly opt-in or cache:
- `$XDG_CACHE_HOME/moabile` (`~/.cache/moabile`) caches `frida-server` downloads and per-version
  client virtual environments — all removable at once with `p`.
- `$XDG_CONFIG_HOME/moabile/presets.json` (`~/.config/moabile/presets.json`) holds your named
  Frida/Objection argument presets if you choose to save any with `Ctrl+S`. Never created
  otherwise, and unlinked automatically once the last preset is deleted with `d`.

While an iOS panel is open, ssh's multiplexing socket lives in the temporary
directory — an empty file holding no data of yours, unlinked when the panel
closes. A crash leaves it there, and the next run clears the one it finds.

## Tests

Headless, driven by fake tools on `PATH`, no device required:

```bash
python3 test_moabile.py
```

It prints a `PASS` line per check and `all good` at the end. Run it directly as a script
(not under pytest). One copy at a time —
it opens real local ports for the usb tunnel, so two runs at once collide.

Coverage (100% statement coverage):

```bash
python3 -m coverage run --source=moabile test_moabile.py && python3 -m coverage report -m
```

Lint & Type Check:

```bash
ruff check .
mypy moabile.py test_moabile.py
```

## Scope

A testing tool for devices you own or are authorised to test. It talks to
whatever is plugged in over the phone's own debug interfaces — that is the job,
and it is yours to have permission for.

## License

MIT — see [LICENSE](https://github.com/bertifrancesco/MOABile/blob/main/LICENSE).
