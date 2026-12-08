# Pinned local coefficients for Levi-stabilized Jacquet integrals

This module restates the four statements of
`Langlands.Representation.Shahidi.PinnedLocalCoefficientStatements` with the comparison
`IsLeviLocalCoefficientGammaComparison` of `Langlands.Representation.Shahidi.LeviLocalCoefficient`
in place of `IsLocalCoefficientGammaComparison`, and proves the corollary corresponding to
`localCoefficientGamma_of_uniform`. The local coefficient in the comparison is defined by
Jacquet integrals stabilized relative to the upper unipotent group of the Levi subgroup
normalizing the integrated radical; the page of
`Langlands.Representation.Shahidi.LeviJacquetIntegral` explains why the published
stabilization over all compact open additive subgroups is replaced (it fails at ranks
`(2, 1)`). Binders, universes, hypotheses and measures are those of the published
statements.

| published | restated |
| --- | --- |
| `UniformLocalCoefficientGammaStatement` | `LeviUniformLocalCoefficientGammaStatement` |
| `PinnedLocalCoefficientGammaStatement` | `LeviPinnedLocalCoefficientGammaStatement` |
| `PinnedLocalCoefficientEvaluationStatement` | `LeviPinnedLocalCoefficientEvaluationStatement` |
| `PinnedLocalCoefficientReductionStatement` | `LeviPinnedLocalCoefficientReductionStatement` |
| `localCoefficientGamma_of_uniform` | `leviLocalCoefficientGamma_of_uniform` |

## Setting

`p` is a prime, `F` a p-adic field with its canonical topological data, `ψ` a unitary
additive character of `F`, and `ν` the Haar measure on `F` self-dual for `ψ`
(`LocalFactor.PadicAbelian.SelfDualHaar`). `π₁` of `GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)` are
generic (`Whittaker.IsGeneric`), and `ω` is the central character of `π₂`
(`Classification.HasGLCentralCharacter`). For measures `μ`, `μJ`, `μJ'`,
`IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω μ μJ μJ'` says that the local
coefficient `C_χ(s, π₁ ⊗ π₂)` exists for the intertwining measure `μ` and the
Levi-stabilized Jacquet functionals with measures `μJ`, `μJ'`, and equals
`ω(−1)^(m+1) γ(s, π₁ × π̃₂, ψ)`. Write `ν^(r×c)` for the product measure
`rectangularMeasure ν r c` on `r × c` matrices.

## The statements

**`LeviUniformLocalCoefficientGammaStatement`.** For `ψ` of conductor zero:

1. for all `m, n` there are additive Haar measures `ν_I`, `ν_J` on `F` such that for all
   generic `π₁`, `π₂` with central character `ω` of `π₂`, the comparison holds with
   `ν_I^((n+1)×(m+1))`, `ν_J^((n+1)×(m+1))` and `ν_J^((m+1)×(n+1))`;
2. for all `n > 0` there is an equal-rank measure datum `d` over the integer ring,
   satisfying the geometric normalization `IsEqualRankGeometricNormalized` with the
   normalized absolute value, such that for all generic `π₁`, `π₂` of `GL_(n+1)(F)` with
   central character `ω` of `π₂` the comparison holds with `d.intertwining`, `d.jacquet`
   and `d.swappedJacquet`.

The measures are chosen before the representations. This is the form of Shahidi 1984,
Theorem 5.1 together with the remark on printed page 68 that the normalized measures are
independent of `π₁` and `π₂`. Theorem 5.1 is proved under the convention of printed page
70 that the largest ideal of `F` on which `ψ` is trivial is the integer ring, that is, for
`ψ` of conductor zero; in that setting it asserts both the identity and the existence of
the normalized measures, and this statement keeps that hypothesis and that existential
form.

**`leviLocalCoefficientGamma_of_uniform`** (proved): the uniform statement implies
`LeviLocalCoefficientGammaStatement` (`Langlands.Representation.Shahidi.LeviLocalCoefficientGammaStatement`).
Measures chosen before the representations serve each pair: the proof specializes the
universally quantified representations in each part.

**`LeviPinnedLocalCoefficientGammaStatement`.** For every `ψ` (of any conductor), all
`m, n`, generic `π₁`, `π₂` and central character `ω` of `π₂`, the comparison holds with
all three measures built from `ν`: `ν^((n+1)×(m+1))` for the intertwining integral and the
Jacquet functional, and `ν^((m+1)×(n+1))` for the swapped Jacquet functional. This pinned
form is not printed in Shahidi 1984: the theorem there is stated for `ψ` of conductor zero
with measures whose existence it asserts. The statement for every conductor with the three
self-dual product measures is a derived Library formulation, the restatement of the
published `PinnedLocalCoefficientGammaStatement`; the reduction statement below records
how it would follow from the uniform statement and one evaluation at each pair of ranks.

**`LeviPinnedLocalCoefficientEvaluationStatement`.** For `ψ` of conductor zero and all
`m, n`, there are generic `π₁` of `GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)` (on carriers in the
universe `uV`), with central character `ω` of `π₂`, for which the pinned comparison holds.

**`LeviPinnedLocalCoefficientReductionStatement`.** The implication
`LeviUniformLocalCoefficientGammaStatement → LeviPinnedLocalCoefficientEvaluationStatement →
LeviPinnedLocalCoefficientGammaStatement`.

## Relation to the published statements

At ranks `(1, 1)` the Levi unipotent groups are trivial and the Levi-stabilized Jacquet
predicates are equivalent to the published ones (`hasLeviJacquetIntegral_zero_zero_iff`,
`hasLeviSwappedJacquetIntegral_zero_zero_iff`), so the comparisons agree there. The
published pinned evaluation asserts, at every pair of ranks, a local coefficient defined by
stabilization over all compact open additive subgroups, which the ranks `(2, 1)` computation
on the page of `LeviJacquetIntegral` rules out over `ℚ₃(i)`. The restated statements ask for
stabilization over the truncations stable under the Levi unipotent group only.

## Sources

- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`): the definition (0.3)
  of `C_χ` and the announcement of Theorem 5.1 with the independence of the normalized
  measures from the representations, printed page 68; the convention that `ψ` has
  conductor zero, printed page 70; the integrals (0.1), (0.2) and the relation (0.3),
  printed page 72; the measures, printed pages 75–77; Theorem 5.1 and (5.2), printed page
  103.
- F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), 297–355
  (`shahidi-1981-certain-l`): Theorem 3.1, printed page 333, the local coefficient.
- H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464 (`jpss-1983-rankin-selberg`): the local functional
  equations, Theorem (2.7)(iii), displays (1) and (2), printed page 391; the definition
  (3.1)(2) of the gamma factor `γ(s, π × π', ψ)` as `ε` times the ratio of the `L`-factors,
  printed page 404; its multiplicativity, Theorem (3.1), printed pages 404–405.
