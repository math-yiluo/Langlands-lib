# Shahidi's local coefficient on Levi-stabilized Jacquet integrals

This module restates the predicates of Shahidi's local-coefficient chain on the
Levi-stabilized Jacquet integrals `HasLeviJacquetIntegral` and
`HasLeviSwappedJacquetIntegral` of `Langlands.Representation.Shahidi.LeviJacquetIntegral`.
Each definition is the published one with only the Jacquet predicates replaced:
`HasJacquetIntegral` by `HasLeviJacquetIntegral`, and `HasSwappedJacquetIntegral` by
`HasLeviSwappedJacquetIntegral`. Everything else (the intertwining integral, the function
sets, the functionals, the measures, the half-plane, the gamma factor) is unchanged. The
reason for the replacement is recorded on the page of `LeviJacquetIntegral`: the published
stabilization fails at ranks `(2, 1)`.

The source is Shahidi, *Fourier transforms of intertwining operators and Plancherel
measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`). Printed
page 72 defines the intertwining integral (0.1), the Whittaker functional (0.2) of
`I(s, π)`, and the local coefficient by

  (0.3) `λ^(−s)_(π')(A(s, π, w_(m,n)) f) = C_χ(s, π)^(−1) λ^s_π(f)` for all `f ∈ I(s, π)`,

with `π = π₁ ⊗ π₂`, `π' = π₂ ⊗ π₁`, and `λ^(−s)_(π')` the Whittaker functional of
`I(−s, π')` given by the display after (0.3). Printed page 68 restates (0.3) and announces
Theorem 5.1. Shahidi (1981), *On certain L-functions*, Amer. J. Math. 103 (1981), 297–355
(`shahidi-1981-certain-l`), Theorem 3.1, printed page 333, is the general definition.

## Generic predicates (namespace `Langlands.Shahidi`)

`F` is a field with a topology making it a topological ring and a measurable space, `ρ` a
representation of a group `H` on `V`, `ℓ, ℓ'` linear functionals on `V`, `μ` and `μJ`
measures on `(n+1) × (m+1)` matrices and `μJ'` a measure on `(m+1) × (n+1)` matrices.

- `SatisfiesLeviLocalCoefficientEquation m n ψ ρ ℓ ℓ' μ μJ μJ' f c`, for
  `f : GL_(m+n+2)(F) → V` and `c ∈ ℂ`: `c ≠ 0`, and there are `A`, `z`, `z'` with
  - `HasIntertwiningIntegral (m+1) (n+1) ρ μ f A` (the integral (0.1) of `f` is `A`),
  - `HasLeviJacquetIntegral m n ψ ℓ μJ f z` (the Jacquet integral (0.2) of `f`, stabilized
    relative to `N_(n+1) × N_(m+1)`, is `z`),
  - `HasLeviSwappedJacquetIntegral m n ψ ℓ' μJ' A z'` (the swapped Jacquet integral of
    `A`, stabilized relative to `N_(m+1) × N_(n+1)`, is `z'`), and
  - `z' = c⁻¹ z`.

  This is (0.3) at one function with `C_χ(s, π) = c`.
- `IsLeviLocalCoefficientAt m n ψ ρ ℓ ℓ' μ μJ μJ' S c`: every `f ∈ S` satisfies
  `SatisfiesLeviLocalCoefficientEquation … f c`.
- `IsLeviLocalCoefficient m n ψ ρ ℓ ℓ' μ μJ μJ' q S C`, for a family `S s` of function sets
  and `C ∈ ℂ(X)`: there is `a ∈ ℝ` such that for every `s` with `Re s > a`, the denominator
  of `C` does not vanish at `q^(−s)` (`spectralPoint q s`), some `f ∈ S s` has a nonzero
  Levi-stabilized Jacquet integral, and `IsLeviLocalCoefficientAt … (S s) (C(q^(−s)))`.

## p-adic predicates (namespace `Langlands.PadicField.TopologicalData`)

`T` is topological data of a p-adic field `F`, with residue cardinality `q`. The topology
of `T` makes `F` a topological ring (`localCoefficientGammaTopologicalRing T`).

- `T.IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ' ℓ₁ ℓ₂ C`: the generic
  `IsLeviLocalCoefficient` for the representation `pairRepresentation π₁ π₂` on
  `V₁ ⊗ V₂`, the functional `ℓ₁ ⊗ ℓ₂` (`pairFunctional ℓ₁ ℓ₂`) on both sides, `q` the
  residue cardinality of `T`, and the function sets `T.shahidiSourceFunctions π₁ π₂ s`
  (the functions of the p-adic `I(s, π₁ ⊗ π₂)`).
- `T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C`: `π₁` and `π₂` have nonzero standard
  Whittaker functionals, and `T.IsLeviShahidiLocalCoefficientFor … ℓ₁ ℓ₂ C` holds for all
  nonzero standard Whittaker functionals `ℓ₁` of `π₁` and `ℓ₂` of `π₂`.
- `T.IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ Λ`, for a linear functional `Λ` on
  `T.ShahidiSourceSpace … s π₁ π₂` (the space of `I(s, π₁ ⊗ π₂)`): for every section `f`,
  `HasLeviJacquetIntegral m n ψ (ℓ₁ ⊗ ℓ₂) μ (T.shahidiSourceEval … f) (Λ f)`. So `Λ` is the
  total Levi-stabilized Jacquet functional (0.2).
- `T.IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ Λ`, for `Λ` on
  `T.ShahidiTargetSpace … s π₁ π₂` (the space of `I(−s, π₂ ⊗ π₁)`): for every section `f`,
  `HasLeviSwappedJacquetIntegral m n ψ (ℓ₂ ⊗ ℓ₁) μ (T.shahidiTargetEval … f) (Λ f)`.

The published `IsShahidiLocalCoefficientFor`, `IsSourceJacquetFunctional` and
`IsTargetJacquetFunctional` install the same topological-ring structure through a private
theorem of their own modules; the definitions here use the public
`localCoefficientGammaTopologicalRing T`, a proof of the same proposition
(`IsTopologicalRing` is a proposition, so the two instances are equal).

## The gamma comparison (namespace `Langlands.Shahidi`)

`IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω μ μJ μJ'`, for a p-adic field `F` with
its canonical topology and the Borel measurable structure: there are rational functions
`C` and `G` with

- `F.canonicalTopologicalData.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C`,
- `IsPadicSymmetricGammaFactor F ψ ν π₁ π̃₂ G`, `G` the JPSS gamma factor
  `γ(s, π₁ × π̃₂, ψ)` for the self-dual measure `ν`, and
- `C = ω(−1)^(m+1) G`.

This is the identity (5.2) of Shahidi 1984, Theorem 5.1, printed page 103,
`C_χ(s, π₁ ⊗ π₂) = ω₂(−1)^m ε'(s, π₁ × π̃₂, ψ)` with Shahidi's rank `m` equal to `m + 1`
here, and `ε'` the JPSS gamma factor (Jacquet–Piatetski-Shapiro–Shalika, *Rankin–Selberg
convolutions*, Amer. J. Math. 105 (1983), 367–464 (`jpss-1983-rankin-selberg`), §3, (3.1)
(2), printed page 404). It is the published `IsLocalCoefficientGammaComparison` with
`IsShahidiLocalCoefficient` replaced by `IsLeviShahidiLocalCoefficient`; the conventions
(rank order, contragredient, measure `ν`) are those recorded on the page of
`Langlands.Representation.Shahidi.LocalCoefficientGammaStatement`.

## Scope

The module contains only definitions. It proves no uniqueness, existence or rationality
of the coefficient.
