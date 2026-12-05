#!/usr/bin/env python3
"""Generate publication-grade 4-panel figure for ARR-2026-5JHSRFTNKG8Z49RC v2."""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams["pdf.fonttype"] = 42
plt.rcParams["ps.fonttype"] = 42
plt.rcParams["font.family"] = "serif"
plt.rcParams["font.size"] = 9.5

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    rep = json.loads((ROOT / "verification_report.json").read_text(encoding="utf-8"))
    out_png = ROOT / "paper" / "fig1_strassen_v2_certificates.png"
    out_png.parent.mkdir(parents=True, exist_ok=True)

    fig, axes = plt.subplots(2, 2, figsize=(11.0, 7.6), dpi=220)

    # Panel (a): Exact Pochhammer lower envelope D_lb(a) vs a^(4/3) and (2a-1)^(4/3)
    ax = axes[0, 0]
    xs = list(range(1, 21))
    d_lb = []
    num, den = 1, 1
    for a in xs:
        if a >= 2:
            num *= (3 * (a - 1) + 1)
            den *= (3 * (a - 1))
        d_lb.append(((3 * a - 1) / 2.0) * (num / den))
    a43 = [a ** (4.0 / 3.0) for a in xs]
    ceil34 = [(2 * a - 1) ** (4.0 / 3.0) for a in xs]
    ax.plot(xs, ceil34, "--", color="#64748b", lw=1.6, label=r"$(2a-1)^{4/3}$ ($t=3/4$ ceiling)")
    ax.plot(xs, d_lb, "o-", color="#1d4ed8", ms=4.0, lw=1.8, label=r"Exact $D_{\mathrm{lb}}(a)$ (Thm. 5)")
    ax.plot(xs, a43, "s-", color="#059669", ms=3.5, lw=1.5, label=r"$a^{4/3}$ floor (Thm. 7)")
    ax.fill_between(xs, a43, d_lb, color="#93c5fd", alpha=0.25)
    ax.set_title(r"(a) Universal Ordered-Ring Growth ($a^{4/3} \leq D_{\mathrm{lb}}(a) \leq P(a,a)$)")
    ax.set_xlabel(r"Dimension $a$")
    ax.set_ylabel(r"Diagonal profile value")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8.2, loc="upper left")

    # Panel (b): Minimal refutation thresholds a*(t) vs excess omega - 9/4
    ax = axes[0, 1]
    trows = rep["pillar1_ordered_ring_profiles_and_thresholds"]["minimal_refutation_thresholds"]
    excess = [3.0 * (r["p"] / r["q"]) - 2.25 for r in trows]
    astars = [r["a_star"] for r in trows]
    ax.loglog(excess, astars, "o-", color="#b91c1c", ms=6.0, lw=1.8)
    offsets = [(8, 8), (8, 8), (8, 8), (-78, -14), (8, 8), (8, -6)]
    math_labels = [r"$\omega=3$", r"$\omega=27/10$", r"$\omega=5/2$", r"$\omega=27/11$", r"$\omega=12/5$", r"$\omega=7/3$"]
    for (r, ex, a_s), (dx, dy), mlbl in zip(zip(trows, excess, astars), offsets, math_labels):
        ax.annotate(
            f"{mlbl}\n$a^*={a_s:,}$",
            xy=(ex, a_s),
            xytext=(dx, dy),
            textcoords="offset points",
            fontsize=7.5,
            color="#7f1d1d",
        )
    ax.set_xlim(0.05, 1.45)
    ax.set_ylim(2.2, 7e8)
    ax.set_title(r"(b) Exact Minimal Refutation Thresholds $a^*(t)$ (Thms. 8 & 20)")
    ax.set_xlabel(r"Supercritical excess $\omega - 9/4 = 3t - 9/4$")
    ax.set_ylabel(r"Minimal contradiction $a^*(t)$ (log scale)")
    ax.grid(True, which="both", alpha=0.28)

    # Panel (c): Prop. 3.1 exact-max 4x degree tightening
    ax = axes[1, 0]
    p31 = rep["pillar3_prop31_and_lemma42_bijections"]["prop31_rows"]
    ms = [r["M"] for r in p31]
    orig = [r["paper_bound_sq"] for r in p31]
    tight = [r["exact_max_weight"] for r in p31]
    ax.plot(ms, orig, "s--", color="#94a3b8", lw=1.6, ms=4.5, label=r"Literature bound $(M-1)^2$")
    ax.plot(ms, tight, "o-", color="#7c3aed", lw=2.0, ms=5.0, label=r"Exact max $\lfloor (M-1)/2 \rfloor^2$ (Thm. 15)")
    ax.fill_between(ms, tight, orig, color="#ddd6fe", alpha=0.4)
    ax.set_title(r"(c) Prop. 3.1 Exact $4\times$ Degeneration Degree Tightening")
    ax.set_xlabel(r"Parameter $M$ ($L = 5M$)")
    ax.set_ylabel(r"Maximum surviving weight $(g-h)^2$")
    ax.grid(True, alpha=0.3)
    ax.legend(fontsize=8.2, loc="upper left")

    # Panel (d): Lemma 4.2 survival fraction 3a/(4a-1) & Lemma 4.1 exact cross-block count a-1
    ax = axes[1, 1]
    aa = list(range(1, 16))
    surv_frac = [(3 * a) / (4 * a - 1) for a in aa]
    ax.plot(aa, surv_frac, "o-", color="#0f766e", lw=1.9, ms=4.8, label=r"Lem. 4.2 survival $\frac{3a}{4a-1}$ (Thm. 17)")
    ax.axhline(0.75, color="#0f766e", ls=":", lw=1.4, label=r"Asymptotic limit $3/4$")
    ax2 = ax.twinx()
    ax2.bar(aa, [a - 1 for a in aa], width=0.45, color="#f59e0b", alpha=0.35, label=r"Lem. 4.1 cross-block $a-1$ (Thm. 13)")
    ax.set_title(r"(d) Lem. 4.2 Survival Fraction & Lem. 4.1 Cross-Block NNZ")
    ax.set_xlabel(r"Dimension $a$ ($h = a$ diagonal)")
    ax.set_ylabel(r"Weight-0 survival fraction", color="#0f766e")
    ax2.set_ylabel(r"Exact cross-block NNZ ($a-1$)", color="#b45309")
    ax.set_ylim(0.70, 1.03)
    ax.grid(True, alpha=0.3)
    lines1, labels1 = ax.get_legend_handles_labels()
    lines2, labels2 = ax2.get_legend_handles_labels()
    ax.legend(lines1 + lines2, labels1 + labels2, fontsize=7.8, loc="upper center")

    fig.suptitle(
        "ARR-2026-5JHSRFTNKG8Z49RC v2 — Universal Ordered-Ring Spectral Profiles, Unimodular Filtration & Exact Bijections",
        fontsize=11.0,
        fontweight="bold",
        y=0.985,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.96])
    fig.savefig(out_png, dpi=220)
    plt.close(fig)
    print(f"Wrote {out_png} ({out_png.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
