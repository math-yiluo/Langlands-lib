# Shahidi's Theorem 5.1 for Levi-stabilized Jacquet integrals

This module states `LeviLocalCoefficientGammaStatement`, the published
`LocalCoefficientGammaStatement` (`Langlands.Representation.Shahidi.LocalCoefficientGammaStatement`)
with the comparison `IsLocalCoefficientGammaComparison` replaced by
`IsLeviLocalCoefficientGammaComparison` (`Langlands.Representation.Shahidi.LeviLocalCoefficient`).
The local coefficient in the comparison is therefore defined by Jacquet integrals stabilized
relative to the upper unipotent group of the Levi subgroup normalizing the integrated
radical (`HasLeviJacquetIntegral`, `HasLeviSwappedJacquetIntegral`). The binders, universes,
hypotheses and measures are those of the published statement. The page of
`Langlands.Representation.Shahidi.LeviJacquetIntegral` explains the replacement: the
published stabilization over all compact open additive subgroups fails at ranks `(2, 1)`.

The module contains only the definition; it proves nothing.

## Source

Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*,
Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`), Theorem 5.1, printed page 103:
for irreducible admissible non-degenerate `π₁` of `GL_m(F)` and `π₂` of `GL_n(F)` there is a
normalization of the measures defining `C_χ(s, π₁ ⊗ π₂)` such that

  (5.2) `C_χ(s, π₁ ⊗ π₂) = ω₂(−1)^m ε'(s, π₁ × π̃₂, ψ)`,

with `ω₂` the central character of `π₂` and `ε'` the factor of printed page 68,
`ε'(s, π₁ × π₂, ψ) = ε(s, π₁ × π₂, ψ) L(1 − s, π̃₁ × π̃₂) / L(s, π₁ × π₂)`, which is the
gamma factor of Jacquet–Piatetski-Shapiro–Shalika, *Rankin–Selberg convolutions*, Amer. J.
Math. 105 (1983), 367–464 (`jpss-1983-rankin-selberg`), §3, (3.1) (2), printed page 404.
The measure normalization for equal ranks is on printed pages 75–77. The conventions
(rank order, the shift of ranks by one, the contragredient, the self-dual measure `ν`) are
recorded on the page of `LocalCoefficientGammaStatement` and are unchanged here.

## The statement

`LeviLocalCoefficientGammaStatement` asserts: for every prime `p`, every p-adic field `F`
with its canonical topological data, every unitary additive character `ψ` of conductor
zero (largest trivial ideal `𝒪`), and the Haar measure `ν` on `F` self-dual for `ψ`,

1. **All ranks.** For all `m, n`, all generic `π₁` of `GL_(m+1)(F)` and `π₂` of
   `GL_(n+1)(F)` and every character `ω` of `F^×` that is the central character of `π₂`,
   there are additive Haar measures `ν_I` and `ν_J` on `F` such that
   `IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω (ν_I^((n+1)×(m+1)))
   (ν_J^((n+1)×(m+1))) (ν_J^((m+1)×(n+1)))`: with the product measure of `ν_I` for the
   intertwining integral `A(s, π, w_(m,n))` and the product measures of the same `ν_J` for
   both Levi-stabilized Jacquet functionals, the local coefficient exists and
   `C_χ(s, π₁ ⊗ π₂) = ω(−1)^(m+1) γ(s, π₁ × π̃₂, ψ)`.
2. **Equal ranks.** For all `n > 0`, generic `π₁` and `π₂` of `GL_(n+1)(F)` and central
   character `ω` of `π₂`, there is an equal-rank measure datum `d` over the integer ring,
   satisfying the geometric normalization `IsEqualRankGeometricNormalized` of pages 75–77
   with the normalized absolute value, such that the same comparison holds with the
   measures `d.intertwining`, `d.jacquet` and `d.swappedJacquet`.

These measures are additive Haar measures on the radicals, so they are invariant under the
Levi unipotent actions (page of `LeviJacquetIntegral`).

## Relation to the published statement

The published statement asserts the comparison for the local coefficient defined by
`HasJacquetIntegral` and `HasSwappedJacquetIntegral`. At ranks `(1, 1)` (`m = n = 0`) the
Jacquet predicates are equivalent (`hasLeviJacquetIntegral_zero_zero_iff`,
`hasLeviSwappedJacquetIntegral_zero_zero_iff`), so the two comparisons agree there. Beyond
ranks `(1, 1)` they differ: the restated comparison quantifies over the truncations stable
under the Levi unipotent group only.
