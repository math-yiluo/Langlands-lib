# The canonical map from the zero extension to the direct image

The module `Langlands.Correspondence.Laumon.ZeroExtensionDirectImage`, namespace
`Langlands.Henniart.Laumon`, proves two facts on the pro-étale derived categories of module
objects of weil-conjectures. For an open immersion `j : U ⟶ X`, the pullback `Lj^*` inverts the
canonical map `j_! K ⟶ Rj_* K`. For any morphism `j : U ⟶ X` and any weakly étale `w : W ⟶ X`
whose range misses the range of `j`, `Lw^* Rj_* K = 0`.

It imports, from weil-conjectures,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection`,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerStarFullyFaithful`,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale` and
`WeilConjectures.TraceFormula.ShriekTraceFunctionInduction`.

## Setting

`Λ` is a commutative ring object in condensed abelian groups and complexes live in the derived
category of module objects over `condensedRingObj Λ U` on the pro-étale site of `U`. For an open
immersion `j`, `j_!` is the extension by zero `D((j)_!open⟦Λ⟧)`, `Lj^*` and `Rj_*` are the
derived pullback and direct image. The canonical map `j_! K ⟶ Rj_* K` is the adjoint, under the
adjunction `Lj^* ⊣ Rj_*` (`derivedUpperStarLowerStarAdjunction`), of the inverse of the unit
`K ⟶ Lj^* j_! K` of `j_! ⊣ Lj^*` (`derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction'`),
which is an isomorphism (`isIso_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit`).
This is the map `compactifiedZeroExtensionToDirectImage` of the module `IsolatedNearbyCycles`
for the open immersion of charts of a compactification.

As in `IsolatedNearbyCycles`, the module switches off the weil-conjectures instances
`CategoryTheory.sfbRegularAbMonoidal`, `CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and takes the derived categories of
the local instance `HasDerivedCategory.ofIsGrothendieckAbelian` (priority 20000).

## Contents

- `isIso_leftDerivedUpperStar_map_homEquiv_inv_unit`: for an open immersion `j : U ⟶ X` and `K`
  on `U`, `Lj^*` of the canonical map `j_! K ⟶ Rj_* K` is an isomorphism.
- `isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_of_disjoint`: for a morphism
  `j : U ⟶ X`, a weakly étale `w : W ⟶ X` with `Set.range j.base` and `Set.range w.base`
  disjoint, and `K` on `U`, the object `Lw^* Rj_* K` is zero.

Together with the weil-conjectures lemma
`isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint` (`Lw^* j_! K = 0` under
the same disjointness), the second fact shows that `Lw^*` of the canonical map is an isomorphism
between zero objects.

## Proofs

**`isIso_leftDerivedUpperStar_map_homEquiv_inv_unit`.** Write `x` for the inverse of the unit and
`φ` for its adjoint. The adjunction identity `Adjunction.homEquiv_counit` gives
`Lj^*(φ) ≫ counit_K = x`. The right side is an isomorphism, and the counit `Lj^* Rj_* K ⟶ K` is an
isomorphism for an open immersion (the weil-conjectures instance
`isIso_derivedUpperStarLowerStarAdjunction_counit_of_isOpenImmersion`), so `Lj^*(φ)` is an
isomorphism (`IsIso.of_isIso_comp_right`).

**`isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_of_disjoint`.** The pullback
`U ×_X W` is empty: a point of it would map to a common point of the two ranges. Weakly étale base
change on the ambient derived categories (`isIso_baseChangeMap_of_weaklyEtale`, for the pullback
square of `j` and `w`, whose two vertical maps `w` and `U ×_X W ⟶ U` are weakly étale) identifies
`Lw^* Rj_* K` with `R(pr₂)_* L(pr₁)^* K`, and every complex on the empty scheme is zero
(`isZero_derivedCategory_proEt_of_isEmpty`).

## Provenance

The module is internal to the Library. The first fact is the standard computation of the
restriction of `j_! K ⟶ Rj_* K` to `U`; the second is the standard vanishing of the direct image
away from the closure of the image, here in the form needed on a weakly étale cover. They supply
the generic-fibre step of the proof of Laumon (1987), Lemme (2.5.3.2): for a proper open immersion
`j_η` of generic fibres, `j_{η!} K` and `Rj_{η*} K` agree.

## Axioms

Both theorems report exactly `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`.
