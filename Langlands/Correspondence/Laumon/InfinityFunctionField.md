# The function field of the projective line in the Laurent series at `∞`

Module `Langlands.Correspondence.Laumon.InfinityFunctionField`, namespace
`Langlands.Henniart.Laumon`. Throughout, `k` is a field and `ℙ¹ = ProjectiveLine (Spec k)` (of
weil-conjectures) with function field `K(ℙ¹)`.

## Setting

The end trait at `∞` (module `Traits`) is `Spec (endRing k)`. Here `endField k` is the separable
closure of `k(t)` in `k((t))`, and `endRing k` consists of its elements that are power series;
it is a henselian discrete valuation ring with uniformizer `t` (`henselianLocalRing_endRing`,
module `EndRingDvr`). So the end trait is an equal-characteristic henselian trait with
uniformizer `t`, whose completion is `k[[t]]`, as in G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
(2.1.1), p. 151. The map `endTraitToProjectiveLine k .infinity` sends the trait to `ℙ¹` through
the chart at infinity `z ↦ [1 : z]` with `z = t`. On the punctured trait `t` is invertible and
`[1 : t] = [t⁻¹ : 1]`, so the point lies in the affine chart `x ↦ [x : 1]` at `x = t⁻¹`
(`puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity`, module `EndPointCharts`). Thus
`t = 1/x`, the inverse coordinate at `∞` that Laumon uses explicitly in (2.4.2.1) (ii), (iii),
p. 162. The closed point of the end trait is `endProjectivePoint k .infinity`, which
`endProjectivePoint_infinity` (module `EndProjectiveStalk`) identifies with the point `∞` of
`ℙ¹`. The induced local homomorphism of local rings is
`endStalkHom k .infinity : 𝒪_{ℙ¹,∞} → endRing k`.

This module embeds `K(ℙ¹)` into `k((t))` and shows that the embedding is dense and centered at
`∞`. These are the hypotheses of `exists_placeCompletion_of_embedding` (module
`PlaceCompletionOfEmbedding`) for the place `∞`.

## The local ring at `∞`

- `isClosed_endProjectivePoint_infinity`: the point `∞` is closed. It is the complement of the
  open range of the affine chart (`ProjectiveLine.compl_opensRange_affineChart_eq_singleton`).
- An instance: the local ring `𝒪_{ℙ¹,∞}` is a discrete valuation ring
  (`isDiscreteValuationRing_stalk` of the module `CurveSemilocalRing`, at a closed point).
- `endStalkHom_infinity_injective`: `endStalkHom k .infinity` is injective. Its kernel is prime.
  If it were nonzero, it would be the maximal ideal, because a nonzero prime of a discrete
  valuation ring is maximal. But the maximal ideal contains an element sent to the uniformizer
  `t ≠ 0` of `endRing k` (`exists_endStalkHom_eq_endUniformizer`, module `EndProjectiveStalk`).

## The embedding

- `infinityFunctionFieldHom k : K(ℙ¹) → endField k` (a definition) is the extension to the
  fraction field `K(ℙ¹)` of the injective map `𝒪_{ℙ¹,∞} → endRing k ⊆ endField k`
  (`IsFractionRing.lift`). `infinityFunctionFieldHom_algebraMap` records its value on the local
  ring.
- `specMap_endStalkHom_comp_fromSpecStalk`: the point `Spec (endField k) → Spec 𝒪_{ℙ¹,∞} → ℙ¹`
  is `puncturedEndToLine k .infinity` followed by the affine chart. The spectrum of the closed
  point map composed with `Spec 𝒪_{ℙ¹,∞} → ℙ¹` is the trait map
  (`Scheme.Spec_stalkClosedPointTo_fromSpecStalk`). The punctured trait followed by the trait
  map is computed by `puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity` (module
  `EndPointCharts`), and `puncturedEndToGm` is the lift of `puncturedEndToLine k .infinity`
  through `𝔾_m ⊆ 𝔸¹`.
- `specMap_infinityFunctionFieldHom`: the point of `ℙ¹` given by `infinityFunctionFieldHom k`
  and the generic point is `puncturedEndToLine k .infinity` followed by the affine chart. By
  `specMap_comp_fromSpecStalk_genericPoint` (module `FunctionFieldPoints`) the point factors
  through `Spec 𝒪_{ℙ¹,∞}` via the restriction of `infinityFunctionFieldHom k` to `𝒪_{ℙ¹,∞}`.
  That restriction is `endStalkHom k .infinity`, so the previous lemma applies.
- `endStalkHom_germ_constant`: the germ at `∞` of a constant `c ∈ k` goes to the constant `c` of
  `endRing k`. Both sides are values of the same point at the pulled-back global function `c`
  (`pointRingHom_specMap_comp_fromSpecStalk`, `pointRingHom_appTop_ΓSpecIso_inv`). The point
  lies over `Spec k` through the constants (`puncturedEndToLine_comp_over`).
- `infinityLaurentHom k : K(ℙ¹) → k((t))` (a definition) is `infinityFunctionFieldHom k`
  followed by `endField k ⊆ k((t))`. `infinityLaurentHom_algebraMap` gives its value on the
  local ring as the power series `endPowerSeriesHom k (endStalkHom k .infinity a)`.

## Density

- `exists_infinityLaurentHom_eq`: every rational function `f ∈ k(t) ⊆ k((t))` is in the image of
  `infinityLaurentHom k`. The rational functions with this property form a subfield. It
  contains the constants by `endStalkHom_germ_constant`. It also contains `t`, the image of an
  element of `𝒪_{ℙ¹,∞}` (`exists_endStalkHom_eq_endUniformizer`). By induction it contains the
  polynomials, and it contains `f = num f / denom f`.
- `denseRange_infinityLaurentHom`: `infinityLaurentHom k` has dense range, since `k(t)` is dense
  in `k((t))` (`LaurentSeries.coe_range_dense`).

## Valuations

`v` is the `t`-adic valuation of `k((t))`, with values in `ℤᵐ⁰`.

- `valued_v_ofPowerSeries_le_one`: a power series has `v ≤ 1`
  (`LaurentSeries.val_le_one_iff_eq_coe`).
- `valued_v_ofPowerSeries_lt_one_iff`: a power series `q` has `v(q) < 1` exactly when its
  constant coefficient vanishes. If the constant coefficient is nonzero, `q` is a unit of
  `k[[t]]`. The valuations of `q` and `q⁻¹` are both `≤ 1` and multiply to `1`, so `v(q) = 1`.
  If it vanishes, `q = t q'` and `v(q) ≤ v(t) < 1` (`LaurentSeries.valuation_X_pow`).
- `valued_v_infinityLaurentHom_section`: for an affine open `W ∋ ∞` of `ℙ¹` and `r ∈ Γ(ℙ¹, W)`,
  `v(infinityLaurentHom k r) ≤ 1`, with `< 1` exactly when `r` lies in the prime ideal of `∞` in
  `Γ(ℙ¹, W)`. The image of `r` in `K(ℙ¹)` is that of its germ at `∞`. Its image is therefore the
  power series of `endStalkHom k .infinity (germ r)`, of valuation `≤ 1`. That power series has
  vanishing constant coefficient exactly when `endStalkHom k .infinity (germ r)` lies in the
  maximal ideal of `endRing k` (`mem_maximalIdeal_endRing_iff`). Because `endStalkHom` is
  local, this happens exactly when the germ is not a unit. The stalk at `∞` is the localization
  of `Γ(ℙ¹, W)` at the prime of `∞` (`IsAffineOpen.isLocalization_stalk`). So the germ is a
  non-unit exactly when `r` lies in that prime (`IsLocalization.AtPrime.isUnit_to_map_iff`).

## Axioms

The declarations of this module use only `propext`, `Classical.choice` and `Quot.sound`.
