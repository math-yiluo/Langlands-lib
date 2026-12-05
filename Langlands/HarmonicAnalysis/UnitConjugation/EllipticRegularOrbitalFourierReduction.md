# Elliptic Fourier orbital regularity from local summability of Fourier averages

`EllipticRegularOrbitalFourierReductionStatement` derives the elliptic
case of Harish-Chandra's Theorem 1.1 for finite-dimensional semisimple
nonarchimedean local algebras in characteristic zero. Its premise is
`EllipticFourierAveragingStatement`, the local summability of central
quotient Fourier averages for tests supported on a regular elliptic
Cartan saturation.

The local comparison theorem, applied with Lie algebra Howe finiteness,
identifies a positive multiple of the Fourier orbital distribution
with one such average on every specified compact test support. Choose a
compact open neighborhood of each point in the ambient algebra and use
that neighborhood as the support bound. The averaging premise supplies
a locally integrable density, and dividing by the positive comparison
factor gives a density for the original distribution on the neighborhood.
The local density gluing theorem gives one locally integrable density
representing the distribution on all Schwartz–Bruhat tests.

Harish-Chandra makes the elliptic comparison in *Admissible invariant
distributions on reductive \(p\)-adic groups*, §1.6, Lemma 1.19,
printed pp. 12–13. The Fourier averaging input is Theorem 1.18 in §1.5,
printed p. 12.
`subgroupEllipticRegularOrbitalFourierReduction` uses the elliptic
comparison for an open normal subgroup \(\Gamma\). It assumes Howe
finiteness for \(\Gamma\) and local summability of the weighted
elliptic Fourier average. The subgroup comparison supplies the orbit
indicator as a continuous weight of norm at most one that is invariant
under right shifts by \(\Gamma\). For each compact test support, the
weighted average yields a locally integrable density for a positive
multiple of the subgroup Fourier distribution. The same gluing
argument divides by that scalar on each compact open neighborhood and
produces a density representing all Schwartz–Bruhat tests.
