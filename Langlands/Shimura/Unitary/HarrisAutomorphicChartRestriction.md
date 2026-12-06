# Smooth chart restrictions of Harris automorphic forms

Module `Langlands.Shimura.Unitary.HarrisAutomorphicChartRestriction`.

For a compact open finite level \(U\), take the normalized adelic chart
index and its real unitary lattices from `HarrisCompactArithmeticComponents`.
At a representative \((s,g)\), let \(t\) be the Harris matrix coordinate
of \(s\) and let \(j\) be the inclusion of the real unitary group into the
real matrix similitude group. `harrisAutomorphicChartRestriction` sends a
fixed-level form \(f\) with positive real central character \(\chi\) to the
family of functions \(u\mapsto f(\operatorname{chart}^{-1}(t j(u)),g)\).
The functions descend to the left quotients by the chart lattices.
Conjugation identifies the left lattice action with rational left
translation followed by a change in the finite coordinate within the
right \(U\)-coset. Smoothness follows by composing local smooth extensions
of \(f\) with the real matrix exponential in the unitary charts.

The family of restrictions determines \(f\). In the normalized adelic
group, every point is a normalized rational translate of a chart
representative times an element of the open right subgroup. Its finite
right component acts trivially on \(f\). Multiplying by the positive real
scalar of the rational point restores its unnormalized real component,
so rational invariance expresses the resulting value through the chart
restriction. This introduces a nonzero factor given by \(\chi\).
`automorphicCharacterNormOneRestriction_injective` then recovers \(f\)
from its values on the normalized adelic group.

The restriction commutes with the compact action because the compact
inclusion acts on the unitary coordinate by right translation. It also
commutes with real right derivatives in the multiplier kernel. The matrix
coordinate of the real exponential is the unitary exponential in these
directions, and the multiplier of the exponential is one. Evaluating
both derivatives on a path through the same unitary coordinate gives the
claimed equality.
