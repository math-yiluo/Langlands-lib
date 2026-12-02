# The comparison of nearby cycles for a compactification

The module `Langlands.Correspondence.Laumon.CompactifiedNearbyComparison`, namespace
`Langlands.Henniart.Laumon`, proves the second claim of `IsolatedNearbyCyclesSummandStatement`
(Laumon 1987, Lemme (2.5.3.2)): if `h : X ⟶ Y` is proper on the generic fibres of the strict
charts over `K^nr` and `X ⟶[j] Z ⟶[ḡ] Y` is a compactification of `h`, the comparison
`compactifiedNearbyComparison : Ψ_Y(Rḡ_* j_! K) ⟶ Ψ_Y(R(ḡ ∘ j)_* K)` is an isomorphism for every
complex `K` on `X^nr` (`isIso_compactifiedNearbyComparison`). The theorem holds for every
commutative coefficient ring object `Λ` and every complex `K`; it needs neither `ℓ`-adic
coefficients nor finiteness hypotheses on the charts or on `K`.

It imports `Langlands.Correspondence.Laumon.StrictChartFibreSquares`,
`Langlands.Correspondence.Laumon.ZeroExtensionDirectImage` and, from weil-conjectures,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative` and
`WeilConjectures.SixFunctors.NearbyCycles.RestrictOpens`.

## Setting

The notation is that of the modules `NearbyCycles`, `IsolatedNearbyCycles` and
`StrictChartFibreSquares`. For a ring map `ι : A →+* R^nr` to the strict target trait,
`g : Y ⟶ Spec A`, `h : X ⟶ Y` and a compactification `c : Compactification h` (an open
immersion `c.i : X ⟶ Z` followed by a proper `c.g : Z ⟶ Y`), the strict charts are
`X^nr = strictChart ι (h ≫ g)`, `Z^nr = strictChart ι (c.g ≫ g)` and `Y^nr = strictChart ι g`;
`j = compactificationChartOpen ι g c : X^nr ⟶ Z^nr` and
`ḡ = compactificationChartProper ι g c : Z^nr ⟶ Y^nr` are the chart maps.
`compactifiedZeroExtensionToDirectImage ι Λ g c K : j_! K ⟶ Rj_* K` is the canonical map, and
`compactifiedNearbyComparison ι Λ g c K` is `Ψ_Y` applied to `Rḡ_*` of it, followed by the
composition isomorphism `Rḡ_* Rj_* ≅ R(j ≫ ḡ)_*`. Nearby cycles are the weil-conjectures functor
`Ψ = (traitNearbyModel ι f).nearbyCycles Λ = Lε^* ⋙ Rε_* ⋙ Li^*`: both the maps
`(traitNearbyModel ι f).ε` and `(traitNearbyModel ι f).j` of the model are the inclusion `ε` of
the geometric generic fibre (over `Ω_s`) into the chart, and `i` is the inclusion of the special
fibre. The properness hypothesis is the instance
`IsProper (strictChartGenericMap ι (f₂ := g) h rfl)`, the one in
`IsolatedNearbyCyclesSummandStatement`.

As in `IsolatedNearbyCycles`, the module switches off the weil-conjectures instances
`CategoryTheory.sfbRegularAbMonoidal`, `CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and takes the derived categories of
the local instance `HasDerivedCategory.ofIsGrothendieckAbelian` (priority 20000).

## Contents

- `strictChartGenericMap_compactification`: the maps of generic fibres of `j` and `ḡ` compose to
  the map of generic fibres of `h`.
- `isProper_strictChartGenericMap_compactification`: if `h` is proper on the generic fibres, so
  is the open immersion `j_η` of generic fibres of a compactification.
- `disjoint_range_compactificationChartOpen`: if an open `V` of the geometric generic fibre
  `Z_η̄` misses the range of `j_η̄ : X_η̄ ⟶ Z_η̄`, the image of `V` in `Z^nr` misses the range of
  `j`.
- `isIso_leftDerivedUpperStar_map_compactifiedZeroExtensionToDirectImage`: if `h` is proper on
  the generic fibres, `Lε_Z^*` of the canonical map `j_! K ⟶ Rj_* K` is an isomorphism.
- `isIso_compactifiedNearbyComparison`: **Laumon, Lemme (2.5.3.2), comparison.** If `h` is
  proper on the generic fibres, `compactifiedNearbyComparison ι Λ g c K` is an isomorphism.

## Proofs

**Properness of `j_η`.** `strictChartGenericMap_compactification` rewrites
`strictChartGenericMap_comp` (from `StrictChartFibreSquares`) with `c.comm.symm : c.i ≫ c.g = h`
through `strictChartGenericMap_eq_of_eq`. Then `h_η = j_η ≫ ḡ_η` is proper, `ḡ_η` is separated
(the instance `isSeparated_strictChartGenericMap`, since the proper `c.g` is separated), and
Mathlib's `IsProper.of_comp` gives properness of `j_η`.

**Disjointness.** `j_η̄` is the base change of `j` along `ε_Z`
(`isPullback_traitNearbyGenericMap`). A point `x` of `X^nr` and a point `v` of `V` with the same
image in `Z^nr` lift to a point `p` of the pullback `X_η̄` (Mathlib's
`Scheme.exists_preimage_of_isPullback`) with `j_η̄(p) = v`, which contradicts the hypothesis on
`V`.

**`Lε_Z^*` of the canonical map.** The map `j_η̄` is an open immersion
(`isOpenImmersion_traitNearbyGenericMap`) and proper (`isProper_traitNearbyGenericMap`, from the
properness of `j_η`), so its range is closed. The weil-conjectures criterion
`isIso_of_forall_exists_isIso_leftDerivedUpperStar_map_of_isOpenImmersion` reduces the claim to
an open immersion around each point `z` of `Z_η̄` after which the pullback is invertible.

- If `z` lies in the range of `j_η̄`, take `j_η̄` itself. The composition isomorphisms
  `leftDerivedUpperStarComp` and `leftDerivedUpperStarCompOfEq`, with the commutation
  `j_η̄ ≫ ε_Z = ε_X ≫ j` (`comm_ε` of `traitNearbyModelMap`), identify `Lj_η̄^* Lε_Z^*` of the
  map with `Lε_X^*` applied to `Lj^*` of it. The latter is an isomorphism by
  `isIso_leftDerivedUpperStar_map_homEquiv_inv_unit` (module `ZeroExtensionDirectImage`).
- Otherwise take the open complement `V` of the closed range of `j_η̄`. The composite
  `V ⟶ Z_η̄ ⟶ Z^nr` is weakly étale (`weaklyEtale_traitNearbyModel_ε` and Mathlib's instances) and
  its range misses that of `j` (`disjoint_range_compactificationChartOpen`). Pullback along it
  kills `j_! K` (weil-conjectures' `isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint`)
  and `Rj_* K` (`isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_of_disjoint`, module
  `ZeroExtensionDirectImage`); a map between zero objects is an isomorphism.

**The comparison.** The geometric generic fibre square of `ḡ`
(`isPullback_traitNearbyGenericMap` for `c.g`, with vertical maps `ε_Z` and `ε_Y`) has weakly
étale vertical maps, so the weil-conjectures base change map
`baseChangeMap Λ : Rḡ_* ⋙ Lε_Y^* ⟶ Lε_Z^* ⋙ R(ḡ_η̄)_*` is an isomorphism
(`isIso_baseChangeMap_of_weaklyEtale`). By naturality (`NatIso.isIso_map_iff`),
`Lε_Y^* Rḡ_*` of the canonical map is an isomorphism, since `R(ḡ_η̄)_* Lε_Z^*` of it is. Applying
`Rε_{Y*} ⋙ Li_Y^*` shows that `Ψ_Y Rḡ_*` of the canonical map is an isomorphism, and
`compactifiedNearbyComparison` is its composite with an isomorphism.

## Provenance

The theorem makes precise the first step of the proof of Lemme (2.5.3.2) in Laumon (1987),
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65, p. 167: "On peut supposer `h` propre". Laumon states the reduction without
argument. Its standard justification: as `h_η` is proper, the open immersion `j_η` of a
compactification is proper, hence an isomorphism onto an open and closed part of `Z_η`, so
`j_{η!} K = Rj_{η*} K` on the generic fibre; nearby cycles only depend on the generic fibre, so
`Ψ_Y(Rh_* K) = Ψ_Y(Rḡ_* j_! K)` with `ḡ` proper. The Lean proof carries out the last step with
weakly étale base change along the geometric generic fibres: it checks the generic-fibre identity
after pullback to the geometric generic fibre `Z_η̄`, on the cover of `Z_η̄` by `X_η̄` and the
open complement of its image.

## Axioms

`isIso_compactifiedNearbyComparison` and the other declarations of the module report exactly
`propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
