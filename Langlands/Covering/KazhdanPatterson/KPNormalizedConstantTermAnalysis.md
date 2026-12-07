# Analytic lemmas for the normalized constant term of the Kazhdan–Patterson Eisenstein series

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAnalysis` collects the
lemmas of one and several complex variables used by
`Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermAbstract`. They are internal helpers
for the holomorphy of the normalized constant term of the Kazhdan–Patterson Eisenstein series
(`KPNormalizedConstantTermHolomorphyStatement`); none is taken from a source.

## Lines through a point

All declarations of this part are in the namespace
`Langlands.KazhdanPatterson.NormalizedConstantTerm`.

- `tendsto_add_mul_nhdsNE`: for `b ≠ 0`, `t ↦ a + b t` sends the punctured neighbourhoods of `0`
  to the punctured neighbourhoods of `a`.
- `eventually_analyticAt_add_mul`: a function meromorphic at `a` is analytic at `a + b t` for all
  small `t ≠ 0` (from `MeromorphicAt.eventually_analyticAt`).
- `eventually_ne_zero_add_mul`: a function meromorphic at `a` that does not vanish identically on
  a punctured neighbourhood of `a` is nonzero at `a + b t` for all small `t ≠ 0` (from
  `MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero`).
- `eq_zero_of_eventually_line`: a function continuous at `ν` that vanishes at `ν + t v` for all
  small `t ≠ 0` vanishes at `ν`.
- `root_add_smul`: `n((ν + t v)ᵢ - (ν + t v)ⱼ) = n(νᵢ - νⱼ) + n(vᵢ - vⱼ) t`.
- `genericDirection r` is `k ↦ k`; `genericDirection_sub_ne_zero`: along it every root expression
  `n(νᵢ - νⱼ)`, `i ≠ j`, `n ≠ 0`, is nonconstant.
- `eventually_root_line`: along a line on which `n(νᵢ - νⱼ)` is nonconstant, a function
  meromorphic on `ℂ` and not identically zero near any point is analytic and nonzero at
  `c + n(νᵢ - νⱼ)` for all small `t ≠ 0`.
- `eventually_rootForm_ne_zero`: on such a line the root form
  `n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ))` is nonzero for all small `t ≠ 0`.

## Division by root forms

- `rootForm n q` is the continuous linear form `ν ↦ n(ν_{q.1} - ν_{q.2})` on `ℂʳ`
  (`rootForm_apply`).
- `exists_differentiableOn_prod_mul_eq_of_vanishes_on_roots`: let `S` be a finite set of pairs
  `q = (i, j)` with `i < j`, `n ≠ 0`, `W ⊆ ℂʳ` open and `F` holomorphic on `W` with `F = 0` on
  `W ∩ {νᵢ - νⱼ = ν₀ᵢ - ν₀ⱼ}` for every `q ∈ S`. Then
  `F = (∏_{q ∈ S} n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ))) h` on `W` with `h` holomorphic on `W`. This
  specializes `Langlands.Analysis.SeveralComplex.exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes`
  (module `Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision`). Its hypothesis on
  distinct hyperplanes holds because for distinct pairs `q ≠ q'` with `i < j` some index of `q` is
  not an index of `q'`, and a multiple of the corresponding coordinate vector has value `1` on the
  form of `q` and `0` on the form of `q'`.

## Completed Hecke L-functions

`Langlands.Global.HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero`: a completed Hecke
L-function `Λ` (`HeckeCharacter.IsCompletedLFunction`) does not vanish identically on any
punctured neighbourhood. On the half-plane of absolute convergence `Λ` is nonzero at its analytic
points (`HeckeCharacter.IsCompletedLFunction.exists_mul_mul_eq_one`, with the exponent of
`HeckeEulerProduct.exists_norm_finiteComponent_uniformizer`), so its order at a point there is
finite; since `Λ` is meromorphic on the connected plane its order is finite everywhere
(`MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected`), which is the claim
(`meromorphicOrderAt_eq_top_iff`).
