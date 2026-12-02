# Inverse image on `Ext` groups and the coefficient universe lift

The module `Langlands.Cohomology.EtaleSmoothProperInertia.LiftExt` compares two
maps on `Ext` groups along `f : Z ⟶ X`:

- the Library's inverse image on `Ext` groups of étale sheaves of `R`-modules,
  with `R : Type u`;
- the pullback of weil-conjectures on `Ext` groups of the lifted sheaves of
  `ULift R`-modules in the universe `u + 1`.

It uses the lift `sheafLift R X` of
`Langlands.Geometry.EtaleCoefficientUniverseLift`. It is internal and asserts no
result from the literature.

## Declarations

- `coefficientLiftSelfIso`: the coefficient lift of `R` as a module over itself
  is `ULift R` as a module over itself.
- `sheafLiftUnitSheafIso`: the lift of the constant sheaf `R_X` (`unitSheaf X R`
  of [PullbackExt](PullbackExt.md)) is weil-conjectures' constant sheaf
  `Sheaf.constantRing X.smallEtaleTopology (ULift R)`. The lift commutes with
  sheafification (`sheafComposeNatIso`), hence with constant sheaves.
- An instance: `sheafLift R X` preserves injective objects
  (`injective_sheafLift_obj`).
- `bijective_mapExactFunctor_inverseImage_iff_lift`: for a sheaf `G` of
  `R`-modules on `X_ét` and `m : ℕ`, the inverse image along `f` is bijective on
  `Ext^m(R_X, G)` exactly when the pullback `(f)^*[ModuleCat.{u + 1} (ULift R)]`
  is bijective on `Ext^m(ULift R_X, G↑)`, where `G↑` is the lift of `G`.

## Proof

This is `bijective_mapExactFunctor_iff_of_comm` of
[ExtMapTransfer](../../CategoryTheory/ExtMapTransfer.md) for the square
formed by the two lifts, the inverse image and the pullback. The comparison is
`inverseImageLiftUpperStarIso` of
`Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage`, and the generator
comparison is `sheafLiftUnitSheafIso`. The two hypotheses of the transfer
theorem ask that the lifts on `X` and on `Z` be bijective on `Ext` groups after
composing with the class of an isomorphism. An exact, fully faithful functor
that preserves injective objects is bijective on `Ext`
(Mathlib's `Functor.mapExt_bijective_of_preservesInjectiveObjects`), and
composing with the class of an isomorphism is bijective (`bijective_mk₀_comp`).
