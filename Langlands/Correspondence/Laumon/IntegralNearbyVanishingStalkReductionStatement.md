# The integral stalks of the nearby and vanishing cycles from the finite levels

The module `Langlands.Correspondence.Laumon.IntegralNearbyVanishingStalkReductionStatement`
defines one proposition, `Langlands.Henniart.Laumon.IntegralNearbyVanishingStalkReductionStatement`.
It states the proposition and does not prove it.

## Notation

The notation is that of the page of `Langlands.Correspondence.Laumon.NearbyCycleContinuity`.
`k` is a finite field, `f : X ⟶ Spec (endRing k)` a chart, `ℓ` a prime and `L ⊆ ℚ̄_ℓ` a finite
extension of `ℚ_ℓ` (`PadicAlgCl.FiniteIntermediateField ℓ`) with ring of integers `𝒪_L`. For a
complex `B` of `𝒪_L`-module objects on `X_proét`, `Ψ(B)` is the nearby cycles and `Φ(B)` the
vanishing cycles (`vanishingCycles`) on the strict special fibre, for the ring map
`endStrictRingHom k`. For a rational point `x₀` of `X` over the closed point,
`x = rationalStrictChartPoint x₀ hx₀` is its lift to the strict special fibre. The stalk
cohomology modules are `nearbyStalkCohomology … B x n` for `Ψ(B)` and
`pointStalkCohomology … (vanishingCycles … B) x n` for `Φ(B)`, modules over
`MonObj.Γ (Profinite.padicIntegersRingObj ℓ L.1)`, the global sections of the condensed ring
`𝒪̲_L`.

## The proposition

`IntegralNearbyVanishingStalkReductionStatement` (in universe `u`) is the implication: if
`FiniteNearbyVanishingStalkActionStatement` holds, then for every finite field `k`, every chart
`f : X ⟶ Spec (endRing k)` that is locally of finite type and quasi-compact, every prime `ℓ`
with `ringChar k ≠ ℓ`, every rational point `x₀` with `x₀ ≫ f` the closed point, every `L` and
every complex `B` of `𝒪_L`-module objects on `X` that is derived complete
(`derivedCompleteIntegers`) and bounded constructible (`boundedConstructible`), and every
`n : ℤ`, both `Hⁿ(Ψ(B)_x)` and `Hⁿ(Φ(B)_x)` are finitely generated over
`MonObj.Γ (Profinite.padicIntegersRingObj ℓ L.1)`.

Its conclusion, for all `k`, `X`, `f`, `ℓ`, `x₀`, `L`, `B` and `n`, is the integral clause of
`AdicNearbyVanishingStalkStatement` with the same quantifiers and hypotheses.

## Provenance

This is derived content: the integral level of the derivation described in the section "The
integral and rational levels" of the page of `Langlands.Correspondence.Laumon.NearbyCycleContinuity`,
with the finite level as hypothesis. The argument it records:

- The stalk complexes of `Ψ(B)` and `Φ(B)` at `x` are the terminal sections over `Spec ℤ` of
  derived complete complexes. Pullbacks between quasi-compact quasi-separated schemes and direct
  images preserve derived completeness (weil-conjectures,
  `AlgebraicGeometry.ProEtale.derivedCompleteIntegers_leftDerivedUpperStar_obj` and
  `AlgebraicGeometry.ProEtale.derivedCompleteIntegers_rightDerivedLowerStar_obj`), and so do the
  outer vertices of a distinguished triangle
  (`AlgebraicGeometry.ProEtale.derivedCompleteIntegers_ext₂`); `X` and the strict chart are
  noetherian.
- The reductions modulo `ℓ^(m+1)` of these complexes are the stalk complexes of the reductions of
  `B`: for `Ψ` by `NearbyCyclesReductionStatement`, and for the pullbacks and the direct image by
  the weil-conjectures comparisons for the reductions `𝒪_L ⟶ 𝒪_L/ℓ^(m+1)`. The reduction of `B`
  is bounded constructible, and `ringChar k` is invertible in `𝒪_L/ℓ^(m+1)`, so the finite level
  makes the cohomology groups of the reduced nearby stalks and vanishing stalks finite. For `Φ`
  the reduction of the image of the vanishing-cycles triangle and its long exact cohomology
  sequence give the finiteness from that of the nearby stalks and of the vanishing stalks of the
  reduction of `B`.
- `DerivedCompleteSectionsFiniteStatement` turns derived completeness and finite reductions into
  finite generation.
