# Fibre squares of the maps of strict charts

The module `Langlands.Correspondence.Laumon.StrictChartFibreSquares`, namespace
`Langlands.Henniart.Laumon`, proves that the maps of strict charts of the module
`IsolatedNearbyCycles` and the maps they induce on the generic, special and geometric generic
fibres form Cartesian squares with the inclusions of the fibres. It also proves that the generic
point of the strict trait is an open immersion and that the geometric generic point is weakly
étale. These are the facts on charts that the proofs of the claims of
`IsolatedNearbyCyclesSummandStatement` (Laumon 1987, Lemme (2.5.3.2)) use.

It imports `Langlands.Correspondence.Laumon.IsolatedNearbyCycles` and
`Langlands.Correspondence.Laumon.StrictTargetTraitStructure`.

## Setting

As in the module `NearbyCycles`, `S^nr = Spec R^nr` with `R^nr = endStrictRing k` is the strict
target trait over a field `k`, `K^nr = endUnramifiedField k` is the field in which `R^nr` lies,
`t = strictUniformizer k` is its uniformizer and `Ω_s = endGenericClosure k` is the separable
closure of `endField k` that contains `K^nr`. For a ring map `ι : A →+* R^nr` and
`f : X ⟶ Spec A`, `strictChart ι f = X ×_{Spec A} S^nr` is the strict chart `X^nr`,
`strictChartGeneric ι f` its generic fibre over `K^nr`, `strictChartSpecial ι f` its special
fibre and `traitNearbyGeneric ι f` its geometric generic fibre over `Ω_s`. The model
`traitNearbyModel ι f` (a `NearbyCyclesModel` of weil-conjectures) has the inclusion
`(traitNearbyModel ι f).ε` of the geometric generic fibre into the chart, the composite of the
two first projections, and the inclusion `(traitNearbyModel ι f).i` of the special fibre.

For `u : X₁ ⟶ X₂` with `hu : u ≫ f₂ = f₁`, the module `IsolatedNearbyCycles` defines the chart
map `strictChartMap ι u hu : X₁^nr ⟶ X₂^nr` and the induced maps `strictChartGenericMap`,
`strictChartSpecialMap` and `traitNearbyGenericMap` of the generic, special and geometric
generic fibres, and proves that `strictChartMap ι u hu` is the base change of `u`
(`isPullback_strictChartMap`).

## Contents

The strict trait.

- `strictUnramifiedAlgebra k`: the algebra structure of `K^nr` over `R^nr` given by the inclusion
  `R^nr ⊆ K^nr` (a reducible definition, to be installed locally; it is not an instance).
- `isLocalization_away_strictUniformizer`: with this structure, `K^nr` is the localization of
  `R^nr` away from `t`.
- `isOpenImmersion_strictTraitGenericPoint` (instance): the generic point
  `strictTraitGenericPoint k : Spec K^nr ⟶ S^nr` is an open immersion.
- `isSeparable_unramifiedGenericClosure`: `Ω_s` is separable over `K^nr`.
- `weaklyEtale_unramifiedGenericClosure` (instance): `Spec Ω_s ⟶ Spec K^nr` is weakly étale.

The squares. In each, the vertical maps are the inclusions of the fibres of `X₁^nr` and `X₂^nr`
and the horizontal maps are the maps induced by `u`.

- `isPullback_strictChartGenericMap`: the generic fibre of `X₁^nr` over `K^nr` is the base
  change of that of `X₂^nr` along `strictChartMap ι u hu`.
- `isPullback_strictChartSpecialMap`: the same for the special fibres, with the inclusions
  `(traitNearbyModel ι f₁).i` and `(traitNearbyModel ι f₂).i`.
- `isPullback_traitNearbyGenericMap_fst`: the geometric generic fibre of `X₁^nr` is the base
  change of that of `X₂^nr` along `strictChartGenericMap ι u hu`.
- `isPullback_traitNearbyGenericMap`: the geometric generic fibre of `X₁^nr` is the base change
  of that of `X₂^nr` along `strictChartMap ι u hu`, with the inclusions
  `(traitNearbyModel ι f₁).ε` and `(traitNearbyModel ι f₂).ε`.
- `strictChartSpecialMap_point` and `traitNearbyGenericMap_snd`: the maps of special and of
  geometric generic fibres commute with the projections to the special point and to `Spec Ω_s`.

Consequences.

- `weaklyEtale_traitNearbyModel_ε` (instance): `(traitNearbyModel ι f).ε` is weakly étale.
- Instances: the maps of generic and of geometric generic fibres of an open immersion `u` are
  open immersions (`isOpenImmersion_strictChartGenericMap`,
  `isOpenImmersion_traitNearbyGenericMap`); the chart map of a proper or separated `u` is proper
  or separated (`isProper_strictChartMap`, `isSeparated_strictChartMap`); the map of generic
  fibres of a separated `u` is separated (`isSeparated_strictChartGenericMap`).
- `isProper_traitNearbyGenericMap`: if `strictChartGenericMap ι u hu` is proper, so is
  `traitNearbyGenericMap ι u hu`.
- `strictChartMap_comp`, `strictChartGenericMap_comp`: the chart maps and the maps of generic
  fibres of `u` and `v : X₂ ⟶ X₃` compose to those of `u ≫ v`.
- `strictChartGenericMap_eq_of_eq`: `strictChartGenericMap ι u hu` depends only on `u`.

## Proofs

**The trait.** An element `z` of `K^nr` has `t^N z ∈ R^nr` for some `N`
(`pow_mul_mem_endStrictRing` of `StrictTargetTraitStructure`), so it is the fraction
`(t^N z)/t^N` (`exists_mul_algebraMap_eq_of_pow_mul_mem`); the powers of `t` are units of the
field `K^nr` because `t ≠ 0` (`strictUniformizer_coe_ne_zero`), and the map `R^nr → K^nr` is
injective. This is `IsLocalization.Away`, and Mathlib's `IsOpenImmersion.of_isLocalization`
gives the open immersion. Separability of `Ω_s` over `K^nr` follows from separability of `Ω_s`
over `endField k` (Mathlib's `IntermediateField.isSeparable_tower_top`); the weil-conjectures
theorem `Algebra.IndEtale.of_isSeparable` makes `Ω_s` ind-étale over `K^nr`, and instance search
turns this into weak étaleness of `Spec Ω_s ⟶ Spec K^nr`.

**The squares.** Each fibre square is obtained from Mathlib's pasting law `IsPullback.of_right`:
the outer rectangle formed by the fibre of `X₁^nr` and the composite of the chart map with the
structure map of `X₂^nr` is the defining pullback of the fibre of `X₁^nr` (after rewriting with
`strictChartMap_structure`, `strictChartGenericMap_point`, `strictChartSpecialMap_point` or
`traitNearbyGenericMap_snd`), and the right square is the defining pullback of the fibre of
`X₂^nr`. `isPullback_traitNearbyGenericMap` pastes the squares of
`isPullback_traitNearbyGenericMap_fst` and `isPullback_strictChartGenericMap` vertically
(`IsPullback.paste_vert`); `(traitNearbyModel ι f).ε` is by definition the composite of the two
first projections (weil-conjectures' `NearbyCyclesModel.galoisLayer`).

**Consequences.** `(traitNearbyModel ι f).ε` is a composite of base changes of the weakly étale
maps `Spec Ω_s ⟶ Spec K^nr` and `Spec K^nr ⟶ S^nr` (an open immersion), so it is weakly étale by
Mathlib's instances. Open immersions, proper and separated morphisms are stable under base change
(Mathlib's `MorphismProperty.of_isPullback`), which gives the instances and
`isProper_traitNearbyGenericMap`. The composition lemmas are checked on the components of the
pullbacks (`pullback.hom_ext`).

## Provenance

The module is internal to the Library. Its results are the standard facts that the fibres of a
base change are base changes of the fibres, and that the generic point of a discrete valuation
ring is the open complement of the closed point, applied to the strict charts of
`NearbyCycles`. The Cartesian squares give the fibre diagrams for the proper exchange of SGA 7
XIII (2.1.7.1). Weak étaleness is internal to the pro-étale formalization: it supplies pro-étale
base change in `CompactifiedNearbyComparison`, which proves the comparison needed for Laumon's
reduction to proper `h` in Lemme (2.5.3.2).

## Axioms

Every declaration of the module reports exactly `propext`, `Classical.choice` and `Quot.sound`
under `#print axioms`.
