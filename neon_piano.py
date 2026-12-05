"""
NEON PIANO  -  Colorful Tkinter + SQLite piano app
---------------------------------------------------
* Click keys with the mouse OR play with your computer keyboard
* Neon glow + ripple on every key press
* 8 tones (Grand Piano, Electric, Organ, Square, Saw, Flute, Bell, 8-Bit)
* Volume slider
* SQLite database (piano.db) saves your settings and logs every note you play
* "Stats" window shows your most played notes and recent history

Install the sound engine once (recommended):
    pip install pygame

Without pygame it falls back to winsound (Windows) or afplay/aplay (Mac/Linux).

Keyboard layout
    Lower octave  white: Z X C V B N M      black: S D   G H J
    Upper octave  white: Q W E R T Y U      black: 2 3   5 6 7
    High C: I
"""

import array
import colorsys
import io
import math
import os
import sqlite3
import subprocess
import sys
import tempfile
import threading
import tkinter as tk
import wave
from datetime import datetime

SAMPLE_RATE = 44100
DURATION = 1.0  # seconds per note
DB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "piano.db")
BG = "#0a0a1a"

# (note name, midi number, computer key)
LAYOUT = [
    ("C4", 60, "z"), ("C#4", 61, "s"), ("D4", 62, "x"), ("D#4", 63, "d"),
    ("E4", 64, "c"), ("F4", 65, "v"), ("F#4", 66, "g"), ("G4", 67, "b"),
    ("G#4", 68, "h"), ("A4", 69, "n"), ("A#4", 70, "j"), ("B4", 71, "m"),
    ("C5", 72, "q"), ("C#5", 73, "2"), ("D5", 74, "w"), ("D#5", 75, "3"),
    ("E5", 76, "e"), ("F5", 77, "r"), ("F#5", 78, "5"), ("G5", 79, "t"),
    ("G#5", 80, "6"), ("A5", 81, "y"), ("A#5", 82, "7"), ("B5", 83, "u"),
    ("C6", 84, "i"),
]

# tone name -> (neon button colour, decay speed)
TONES = {
    "Grand Piano": ("#00f5ff", 2.5),
    "Electric":    ("#ff2bd6", 2.0),
    "Organ":       ("#ffe600", 1.0),
    "Square":      ("#39ff14", 1.5),
    "Saw Lead":    ("#ff6a00", 1.5),
    "Flute":       ("#7df9ff", 1.2),
    "Bell":        ("#b967ff", 2.0),
    "8-Bit":       ("#ff3860", 1.8),
}

# Built-in songs (traditional tunes). Format: "NOTE:beats NOTE:beats ..."  (R = rest)
SONGS = {
    "Twinkle Twinkle": (
        "C4:1 C4:1 G4:1 G4:1 A4:1 A4:1 G4:2 F4:1 F4:1 E4:1 E4:1 D4:1 D4:1 C4:2 "
        "G4:1 G4:1 F4:1 F4:1 E4:1 E4:1 D4:2 G4:1 G4:1 F4:1 F4:1 E4:1 E4:1 D4:2 "
        "C4:1 C4:1 G4:1 G4:1 A4:1 A4:1 G4:2 F4:1 F4:1 E4:1 E4:1 D4:1 D4:1 C4:2"),
    "Happy Birthday": (
        "G4:0.75 G4:0.25 A4:1 G4:1 C5:1 B4:2 G4:0.75 G4:0.25 A4:1 G4:1 D5:1 C5:2 "
        "G4:0.75 G4:0.25 G5:1 E5:1 C5:1 B4:1 A4:1 F5:0.75 F5:0.25 E5:1 C5:1 D5:1 C5:2"),
    "Ode to Joy": (
        "E4:1 E4:1 F4:1 G4:1 G4:1 F4:1 E4:1 D4:1 C4:1 C4:1 D4:1 E4:1 E4:1.5 D4:0.5 D4:2 "
        "E4:1 E4:1 F4:1 G4:1 G4:1 F4:1 E4:1 D4:1 C4:1 C4:1 D4:1 E4:1 D4:1.5 C4:0.5 C4:2"),
    "Jingle Bells": (
        "E5:1 E5:1 E5:2 E5:1 E5:1 E5:2 E5:1 G5:1 C5:1.5 D5:0.5 E5:4 "
        "F5:1 F5:1 F5:1.5 F5:0.5 F5:1 E5:1 E5:1 E5:0.5 E5:0.5 E5:1 D5:1 D5:1 E5:1 D5:2 G5:2"),
    "Mary Had a Lamb": (
        "E4:1 D4:1 C4:1 D4:1 E4:1 E4:1 E4:2 D4:1 D4:1 D4:2 E4:1 G4:1 G4:2 "
        "E4:1 D4:1 C4:1 D4:1 E4:1 E4:1 E4:1 E4:1 D4:1 D4:1 E4:1 D4:1 C4:4"),
    "Rainbow Run": None,  # filled in below
}
_up = [n for n, _, _ in LAYOUT]
SONGS["Rainbow Run"] = " ".join("%s:0.2" % n for n in _up + _up[-2::-1]) + " C6:1.5"


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------
def hex_to_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def lerp_color(c1, c2, t):
    a, b = hex_to_rgb(c1), hex_to_rgb(c2)
    r = [int(a[i] + (b[i] - a[i]) * t) for i in range(3)]
    return "#%02x%02x%02x" % tuple(r)


def hsv_hex(h, s=1.0, v=1.0):
    r, g, b = colorsys.hsv_to_rgb(h % 1.0, s, v)
    return "#%02x%02x%02x" % (int(r * 255), int(g * 255), int(b * 255))


def midi_to_freq(m):
    return 440.0 * 2 ** ((m - 69) / 12)


# --------------------------------------------------------------------------
# database
# --------------------------------------------------------------------------
class Database:
    def __init__(self, path):
        self.conn = sqlite3.connect(path)
        self.conn.execute(
            "CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT)")
        self.conn.execute(
            """CREATE TABLE IF NOT EXISTS history (
                   id INTEGER PRIMARY KEY AUTOINCREMENT,
                   note TEXT, tone TEXT, played_at TEXT)""")
        self.conn.commit()

    def get_setting(self, key, default):
        row = self.conn.execute(
            "SELECT value FROM settings WHERE key=?", (key,)).fetchone()
        return row[0] if row else default

    def set_setting(self, key, value):
        self.conn.execute(
            "INSERT OR REPLACE INTO settings(key, value) VALUES(?, ?)", (key, str(value)))
        self.conn.commit()

    def log_note(self, note, tone):
        self.conn.execute(
            "INSERT INTO history(note, tone, played_at) VALUES(?,?,?)",
            (note, tone, datetime.now().strftime("%Y-%m-%d %H:%M:%S")))
        self.conn.commit()

    def total_notes(self):
        return self.conn.execute("SELECT COUNT(*) FROM history").fetchone()[0]

    def top_notes(self, limit=8):
        return self.conn.execute(
            "SELECT note, COUNT(*) c FROM history GROUP BY note ORDER BY c DESC LIMIT ?",
            (limit,)).fetchall()

    def top_tones(self):
        return self.conn.execute(
            "SELECT tone, COUNT(*) c FROM history GROUP BY tone ORDER BY c DESC").fetchall()

    def recent(self, limit=10):
        return self.conn.execute(
            "SELECT note, tone, played_at FROM history ORDER BY id DESC LIMIT ?",
            (limit,)).fetchall()

    def clear_history(self):
        self.conn.execute("DELETE FROM history")
        self.conn.commit()

    def close(self):
        self.conn.close()


# --------------------------------------------------------------------------
# sound engine (pure python synthesis, no numpy needed)
# --------------------------------------------------------------------------
class SoundEngine:
    def __init__(self):
        self.mode = "cmd"
        self.pg = None
        self.volume = 0.8
        self.raw_cache = {}     # (freq, tone) -> raw PCM bytes
        self.snd_cache = {}     # pygame Sound objects
        self.wav_cache = {}     # wav bytes / file paths for fallbacks
        self.tmpdir = tempfile.mkdtemp(prefix="neon_piano_")

        try:
            import pygame
            pygame.mixer.pre_init(SAMPLE_RATE, -16, 1, 512)
            pygame.mixer.init()
            pygame.mixer.set_num_channels(32)
            self.pg = pygame
            self.mode = "pygame"
        except Exception:
            if sys.platform.startswith("win"):
                import winsound  # noqa
                self.mode = "winsound"
            else:
                self.mode = "cmd"

    # ---- synthesis -------------------------------------------------------
    def _render(self, freq, tone):
        decay = TONES[tone][1]
        n = int(SAMPLE_RATE * DURATION)
        buf = array.array("h")
        sin, exp, pi = math.sin, math.exp, math.pi
        two_pi = 2 * pi
        for i in range(n):
            t = i / SAMPLE_RATE
            p = freq * t
            fr = p % 1.0

            if tone == "Grand Piano":
                s = (sin(two_pi * p)
                     + 0.5 * sin(2 * two_pi * p) * exp(-3 * t)
                     + 0.3 * sin(3 * two_pi * p) * exp(-5 * t)
                     + 0.15 * sin(4 * two_pi * p) * exp(-7 * t)) / 1.6
            elif tone == "Electric":
                s = sin(two_pi * p + 2.0 * exp(-4 * t) * sin(two_pi * p))
            elif tone == "Organ":
                s = (sin(two_pi * p) + 0.6 * sin(2 * two_pi * p)
                     + 0.4 * sin(3 * two_pi * p) + 0.25 * sin(4 * two_pi * p)) / 2.25
            elif tone == "Square":
                s = 0.6 if fr < 0.5 else -0.6
            elif tone == "Saw Lead":
                s = (2 * fr - 1) * 0.6
            elif tone == "Flute":
                s = 0.85 * sin(two_pi * p + 0.3 * sin(two_pi * 5 * t)) \
                    + 0.15 * sin(2 * two_pi * p)
            elif tone == "Bell":
                s = (sin(two_pi * p)
                     + 0.5 * sin(two_pi * 2.76 * p) * exp(-3 * t)
                     + 0.3 * sin(two_pi * 5.4 * p) * exp(-5 * t)) / 1.5
            else:  # 8-Bit
                s = 0.6 if fr < 0.25 else -0.6

            env = min(1.0, t / 0.004) * exp(-decay * t) * min(1.0, (DURATION - t) / 0.08)
            buf.append(int(max(-1.0, min(1.0, s * env)) * 0.55 * 32767))
        return buf.tobytes()

    def get_raw(self, freq, tone):
        key = (round(freq, 3), tone)
        data = self.raw_cache.get(key)
        if data is None:
            data = self._render(freq, tone)
            self.raw_cache[key] = data
        return data

    def warm_up(self, tone):
        """Pre-generate all notes for a tone in a background thread."""
        def work():
            for _, midi, _ in LAYOUT:
                self.get_raw(midi_to_freq(midi), tone)
        threading.Thread(target=work, daemon=True).start()

    def set_volume(self, v):
        self.volume = v

    # ---- playback --------------------------------------------------------
    def _wav_bytes(self, raw):
        bio = io.BytesIO()
        with wave.open(bio, "wb") as w:
            w.setnchannels(1)
            w.setsampwidth(2)
            w.setframerate(SAMPLE_RATE)
            w.writeframes(raw)
        return bio.getvalue()

    def play(self, freq, tone):
        key = (round(freq, 3), tone)
        raw = self.get_raw(freq, tone)
        try:
            if self.mode == "pygame":
                snd = self.snd_cache.get(key)
                if snd is None:
                    snd = self.pg.mixer.Sound(buffer=raw)
                    self.snd_cache[key] = snd
                snd.set_volume(self.volume)
                snd.play()
            elif self.mode == "winsound":
                import winsound
                # SND_MEMORY can't be combined with SND_ASYNC, so play from a temp file
                path = self.wav_cache.get(key)
                if path is None:
                    path = os.path.join(self.tmpdir, "%s_%s.wav" % (key[0], tone.replace(" ", "")))
                    with open(path, "wb") as f:
                        f.write(self._wav_bytes(raw))
                    self.wav_cache[key] = path
                winsound.PlaySound(path, winsound.SND_FILENAME | winsound.SND_ASYNC)
            else:
                path = self.wav_cache.get(key)
                if path is None:
                    path = os.path.join(self.tmpdir, "%s_%s.wav" % (key[0], tone.replace(" ", "")))
                    with open(path, "wb") as f:
                        f.write(self._wav_bytes(raw))
                    self.wav_cache[key] = path
                player = "afplay" if sys.platform == "darwin" else "aplay"
                args = [player, path] if player == "afplay" else [player, "-q", path]
                subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except Exception as e:
            print("Sound error:", e)


# --------------------------------------------------------------------------
# main app
# --------------------------------------------------------------------------
class NeonPiano:
    def __init__(self, root):
        self.root = root
        self.db = Database(DB_PATH)
        self.engine = SoundEngine()

        self.tone = self.db.get_setting("tone", "Grand Piano")
        if self.tone not in TONES:
            self.tone = "Grand Piano"
        try:
            vol = float(self.db.get_setting("volume", "0.8"))
        except ValueError:
            vol = 0.8
        self.engine.set_volume(vol)

        self.keys = {}         # note -> dict of canvas items etc.
        self.key_to_note = {}  # computer key -> note
        self.down = set()
        self.fade_jobs = {}
        self.mouse_note = None
        self.hue = 0.0
        self.song_jobs = []

        root.title("NEON PIANO")
        root.configure(bg=BG)
        root.resizable(False, False)

        self.build_ui(vol)
        self.build_keys()
        self.update_tone_buttons()
        self.engine.warm_up(self.tone)

        root.bind("<KeyPress>", self.on_key_press)
        root.bind("<KeyRelease>", self.on_key_release)
        root.bind("<ButtonRelease-1>", self.on_mouse_release)
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.animate_title()

    # ---- UI --------------------------------------------------------------
    def build_ui(self, vol):
        screen_w = self.root.winfo_screenwidth()
        self.ww = max(46, min(84, (screen_w - 60) // 15))   # white key width
        self.wh = int(self.ww * 3.9)                         # white key height
        self.bw = int(self.ww * 0.62)
        self.bh = int(self.wh * 0.6)
        self.margin = 20
        self.canvas_w = self.ww * 15 + self.margin * 2
        self.canvas_h = self.wh + 50

        self.title = tk.Label(self.root, text="\u266B  N E O N   P I A N O  \u266B",
                              font=("Helvetica", 30, "bold"), bg=BG, fg="#00f5ff")
        self.title.pack(pady=(12, 0))

        self.note_label = tk.Label(self.root, text="Press a key!",
                                   font=("Helvetica", 26, "bold"), bg=BG, fg="#ffffff")
        self.note_label.pack(pady=(2, 4))

        # tone buttons
        tone_frame = tk.Frame(self.root, bg=BG)
        tone_frame.pack(pady=4)
        self.tone_buttons = {}
        for name, (color, _) in TONES.items():
            b = tk.Button(tone_frame, text=name, font=("Helvetica", 11, "bold"),
                          bg=BG, fg=color, activebackground=color, activeforeground=BG,
                          bd=0, highlightthickness=2, highlightbackground=color,
                          padx=10, pady=5, cursor="hand2", takefocus=0,
                          command=lambda n=name: self.set_tone(n))
            b.pack(side="left", padx=5)
            self.tone_buttons[name] = b

        # song buttons
        song_frame = tk.Frame(self.root, bg=BG)
        song_frame.pack(pady=4)
        tk.Label(song_frame, text="\u266A Songs:", bg=BG, fg="#ffffff",
                 font=("Helvetica", 11, "bold")).pack(side="left", padx=(0, 6))
        palette = ["#ff2bd6", "#00f5ff", "#ffe600", "#39ff14", "#ff6a00", "#b967ff"]
        for i, sname in enumerate(SONGS):
            color = palette[i % len(palette)]
            tk.Button(song_frame, text="\u25B6 " + sname, font=("Helvetica", 11, "bold"),
                      bg=BG, fg=color, activebackground=color, activeforeground=BG,
                      bd=0, highlightthickness=2, highlightbackground=color,
                      padx=10, pady=5, cursor="hand2", takefocus=0,
                      command=lambda s=sname: self.play_song(s)).pack(side="left", padx=4)
        tk.Button(song_frame, text="\u25A0 Stop", font=("Helvetica", 11, "bold"),
                  bg="#ff3860", fg=BG, activebackground="#ffffff", activeforeground=BG,
                  bd=0, padx=12, pady=5, cursor="hand2", takefocus=0,
                  command=self.stop_song).pack(side="left", padx=(10, 0))
        tk.Label(song_frame, text="Tempo", bg=BG, fg="#00f5ff",
                 font=("Helvetica", 11, "bold")).pack(side="left", padx=(16, 4))
        self.tempo_scale = tk.Scale(song_frame, from_=40, to=200, orient="horizontal",
                                    length=130, bg=BG, fg="#00f5ff", troughcolor="#1b1b3a",
                                    highlightthickness=0, bd=0, takefocus=0)
        self.tempo_scale.set(100)
        self.tempo_scale.pack(side="left")

        # controls row
        ctl = tk.Frame(self.root, bg=BG)
        ctl.pack(pady=6)
        tk.Label(ctl, text="Volume", bg=BG, fg="#39ff14",
                 font=("Helvetica", 11, "bold")).pack(side="left", padx=(0, 6))
        self.vol_scale = tk.Scale(ctl, from_=0, to=100, orient="horizontal", length=180,
                                  bg=BG, fg="#39ff14", troughcolor="#1b1b3a",
                                  highlightthickness=0, bd=0, takefocus=0,
                                  command=self.on_volume)
        self.vol_scale.set(int(vol * 100))
        self.vol_scale.pack(side="left", padx=(0, 20))

        for text, color, cmd in (("\U0001F4CA Stats", "#ffe600", self.show_stats),
                                 ("\U0001F5D1 Clear History", "#ff3860", self.clear_history)):
            tk.Button(ctl, text=text, font=("Helvetica", 11, "bold"), bg=BG, fg=color,
                      activebackground=color, activeforeground=BG, bd=0,
                      highlightthickness=2, highlightbackground=color, padx=10, pady=5,
                      cursor="hand2", takefocus=0, command=cmd).pack(side="left", padx=6)

        self.canvas = tk.Canvas(self.root, width=self.canvas_w, height=self.canvas_h,
                                bg=BG, highlightthickness=0)
        self.canvas.pack(padx=10, pady=(4, 14))
        self.bar = self.canvas.create_rectangle(self.margin, 8, self.canvas_w - self.margin, 14,
                                                fill="#222244", outline="")

    def build_keys(self):
        top = 30
        self.top = top
        whites, blacks = [], []
        white_count = 0
        for idx, (name, midi, ckey) in enumerate(LAYOUT):
            neon = hsv_hex(idx / len(LAYOUT) * 0.85)
            info = {"name": name, "midi": midi, "ckey": ckey, "neon": neon,
                    "black": "#" in name}
            if info["black"]:
                x1 = self.margin + white_count * self.ww - self.bw // 2
                info.update(x1=x1, x2=x1 + self.bw, y1=top, y2=top + self.bh,
                            base="#16162b")
                blacks.append(info)
            else:
                x1 = self.margin + white_count * self.ww
                info.update(x1=x1, x2=x1 + self.ww, y1=top, y2=top + self.wh,
                            base="#f2f2ff")
                white_count += 1
                whites.append(info)
            self.keys[name] = info
            self.key_to_note[ckey] = name

        for info in whites + blacks:
            outline = "#2a2a4a" if not info["black"] else "#000000"
            info["rect"] = self.canvas.create_rectangle(
                info["x1"], info["y1"], info["x2"], info["y2"],
                fill=info["base"], outline=outline, width=2)
            cx = (info["x1"] + info["x2"]) // 2
            info["cx"] = cx
            # computer key label + note name
            if info["black"]:
                fg = "#9a9aff"
                self.canvas.create_text(cx, info["y2"] - 28, text=info["ckey"].upper(),
                                        fill="#ffffff", font=("Helvetica", 13, "bold"))
                self.canvas.create_text(cx, info["y2"] - 12, text=info["name"],
                                        fill=fg, font=("Helvetica", 8))
            else:
                self.canvas.create_text(cx, info["y2"] - 44, text=info["ckey"].upper(),
                                        fill="#222244", font=("Helvetica", 15, "bold"))
                self.canvas.create_text(cx, info["y2"] - 20, text=info["name"],
                                        fill="#6a6a9a", font=("Helvetica", 10))
            # coloured dot at the bottom so the keyboard is colourful even at rest
            dot_y = info["y2"] - (info["y2"] - info["y1"]) * 0.0 - 6
            self.canvas.create_oval(cx - 3, dot_y - 3, cx + 3, dot_y + 3,
                                    fill=info["neon"], outline="")

        # glow outlines (hidden until pressed)
        for info in whites + blacks:
            info["glow"] = self.canvas.create_rectangle(
                info["x1"] - 3, info["y1"] - 3, info["x2"] + 3, info["y2"] + 3,
                outline=info["neon"], width=7, state="hidden")

        # mouse binding on key rectangle + glow outlines (glow outline sits on top)
        for info in whites + blacks:
            for item in (info["rect"],):
                self.canvas.tag_bind(item, "<ButtonPress-1>",
                                     lambda e, n=info["name"]: self.mouse_press(n))

    # ---- tones / volume --------------------------------------------------
    def set_tone(self, name):
        self.tone = name
        self.db.set_setting("tone", name)
        self.update_tone_buttons()
        self.engine.warm_up(name)
        # quick preview note
        self.press("C5", from_ui=True)
        self.root.after(180, lambda: self.release("C5"))

    def update_tone_buttons(self):
        for name, b in self.tone_buttons.items():
            color = TONES[name][0]
            if name == self.tone:
                b.config(bg=color, fg=BG, relief="sunken")
            else:
                b.config(bg=BG, fg=color, relief="flat")
        self.title.config(fg=TONES[self.tone][0])

    def on_volume(self, val):
        v = int(val) / 100.0
        self.engine.set_volume(v)
        self.db.set_setting("volume", v)

    # ---- input -----------------------------------------------------------
    def on_key_press(self, event):
        k = event.keysym.lower()
        note = self.key_to_note.get(k)
        if note:
            self.press(note)

    def on_key_release(self, event):
        k = event.keysym.lower()
        note = self.key_to_note.get(k)
        if note:
            self.release(note)

    def mouse_press(self, note):
        self.mouse_note = note
        self.press(note)

    def on_mouse_release(self, _event):
        if self.mouse_note:
            self.release(self.mouse_note)
            self.mouse_note = None

    # ---- press / release -------------------------------------------------
    def press(self, note, from_ui=False):
        if note in self.down:
            return
        self.down.add(note)
        info = self.keys[note]

        self.engine.play(midi_to_freq(info["midi"]), self.tone)
        self.db.log_note(note, self.tone)

        # cancel any running fade
        job = self.fade_jobs.pop(note, None)
        if job:
            self.root.after_cancel(job)

        neon = info["neon"]
        fill = neon if info["black"] else lerp_color(neon, "#ffffff", 0.25)
        self.canvas.itemconfig(info["rect"], fill=fill, outline=neon, width=4)
        self.canvas.itemconfig(info["glow"], state="normal", outline=neon)
        self.canvas.tag_raise(info["glow"])
        self.canvas.itemconfig(self.bar, fill=neon)
        self.note_label.config(text="%s  \u2022  %s" % (note, self.tone), fg=neon)
        self.ripple(info)

    def release(self, note):
        if note not in self.down:
            return
        self.down.discard(note)
        self.fade(note, 0)

    def fade(self, note, step, steps=10):
        info = self.keys[note]
        if note in self.down:
            return
        t = step / steps
        neon = info["neon"]
        start_fill = neon if info["black"] else lerp_color(neon, "#ffffff", 0.25)
        self.canvas.itemconfig(info["rect"], fill=lerp_color(start_fill, info["base"], t))
        self.canvas.itemconfig(info["glow"], outline=lerp_color(neon, BG, t))
        if step >= steps:
            outline = "#000000" if info["black"] else "#2a2a4a"
            self.canvas.itemconfig(info["rect"], fill=info["base"], outline=outline, width=2)
            self.canvas.itemconfig(info["glow"], state="hidden")
            self.canvas.itemconfig(self.bar, fill="#222244")
            self.fade_jobs.pop(note, None)
            return
        self.fade_jobs[note] = self.root.after(30, lambda: self.fade(note, step + 1, steps))

    def ripple(self, info, step=0, item=None, steps=14):
        cx = info["cx"]
        cy = info["y2"] - (38 if info["black"] else 60)
        if item is None:
            item = self.canvas.create_oval(cx, cy, cx, cy, outline=info["neon"], width=3)
        if step >= steps:
            self.canvas.delete(item)
            return
        r = 10 + step * 5
        self.canvas.coords(item, cx - r, cy - r, cx + r, cy + r)
        self.canvas.itemconfig(item, outline=lerp_color(info["neon"], BG, step / steps))
        self.root.after(22, lambda: self.ripple(info, step + 1, item, steps))

    # ---- auto-play songs -------------------------------------------------
    def play_song(self, name):
        self.stop_song()
        beat_ms = 60000.0 / self.tempo_scale.get()
        t = 0.0
        for token in SONGS[name].split():
            note, beats = token.split(":")
            beats = float(beats)
            if note != "R" and note in self.keys:
                self.song_jobs.append(
                    self.root.after(int(t), lambda n=note: self.press(n)))
                self.song_jobs.append(
                    self.root.after(int(t + beat_ms * beats * 0.85),
                                    lambda n=note: self.release(n)))
            t += beat_ms * beats
        self.song_jobs.append(self.root.after(int(t) + 300, self.song_finished))
        self.note_label.config(text="\u266B Playing: " + name, fg="#ffffff")

    def song_finished(self):
        self.song_jobs = []
        self.note_label.config(text="Song finished \u2014 play your own!", fg="#ffffff")

    def stop_song(self):
        for job in self.song_jobs:
            try:
                self.root.after_cancel(job)
            except Exception:
                pass
        self.song_jobs = []
        for n in list(self.down):
            self.release(n)

    # ---- rainbow title animation ----------------------------------------
    def animate_title(self):
        self.hue = (self.hue + 0.01) % 1.0
        self.title.config(fg=hsv_hex(self.hue))
        self.root.after(80, self.animate_title)

    # ---- stats window ----------------------------------------------------
    def show_stats(self):
        win = tk.Toplevel(self.root)
        win.title("Piano Stats")
        win.configure(bg=BG)
        win.geometry("420x520")

        def heading(text, color):
            tk.Label(win, text=text, font=("Helvetica", 14, "bold"),
                     bg=BG, fg=color).pack(anchor="w", padx=16, pady=(12, 2))

        def body(lines, color="#ffffff"):
            tk.Label(win, text="\n".join(lines) if lines else "(nothing yet)",
                     font=("Courier", 11), bg=BG, fg=color, justify="left").pack(
                anchor="w", padx=28)

        heading("Total notes played: %d" % self.db.total_notes(), "#00f5ff")
        heading("Most played notes", "#ffe600")
        body(["%-5s  %d" % (n, c) for n, c in self.db.top_notes()])
        heading("Favourite tones", "#ff2bd6")
        body(["%-12s %d" % (n, c) for n, c in self.db.top_tones()])
        heading("Recent notes", "#39ff14")
        body(["%-5s %-12s %s" % (n, t, d[11:]) for n, t, d in self.db.recent()])

    def clear_history(self):
        self.db.clear_history()
        self.note_label.config(text="History cleared", fg="#ffffff")

    def on_close(self):
        self.stop_song()
        self.db.close()
        try:
            if self.engine.pg:
                self.engine.pg.mixer.quit()
        except Exception:
            pass
        self.root.destroy()


if __name__ == "__main__":
    root = tk.Tk()
    NeonPiano(root)
    root.mainloop()
