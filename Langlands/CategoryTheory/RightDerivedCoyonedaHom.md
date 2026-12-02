# The cohomology of a right derived sections functor as morphisms in the derived category

The module `Langlands.CategoryTheory.RightDerivedCoyonedaHom` proves that the cohomology of the
right derived functor of a functor of the form `Hom(P, -)` is computed by morphisms in the
derived category.

## Declaration

`Langlands.CategoryTheory.nonempty_homology_rightDerivedFunctor_addEquiv`: let `A` be a
Grothendieck abelian category, `R` a ring, `P` an object of `A` and `G : A ⥤ ModuleCat R` an
additive functor with an isomorphism `e` between `G` followed by the forgetful functor to abelian
groups and `preadditiveCoyoneda.obj (op P)`, the functor `Hom(P, -)` with values in abelian
groups. Then for every object `Y` of the derived category of `A` and every integer `n` there is
an additive isomorphism between `Hⁿ(RG(Y))` and the group of morphisms `P[0] ⟶ Y[n]` in the
derived category, where `P[0]` is `P` placed in degree zero. The statement asserts that such an
isomorphism exists (`Nonempty`).

This is the description of `Hⁿ RHom(P, Y)` as `Hom(P[0], Y[n])` in the derived category, for
functors which become `Hom(P, -)` after forgetting the module structure.

## Proof

The weil-conjectures theorem `CategoryTheory.derived_coyoneda_evaluation` gives, for the
Grothendieck abelian category `A`, a natural isomorphism between `Y ↦ Hom(P[0], Y[n])` and `Hⁿ` of the right derived
functor of `Hom(P, -)`. It remains to compare `Hⁿ(RG(Y))`, after forgetting the `R`-module
structure, with `Hⁿ` of the right derived functor of `Hom(P, -)`. This is a composite of three
isomorphisms:

- the forgetful functor `F` from `R`-modules to abelian groups is exact, so applying it to `Hⁿ`
  is `Hⁿ` of the complex obtained by applying `F` termwise
  (`Functor.mapDerivedCategoryHomologyFunctorIso`, weil-conjectures);
- for the exact functor `F`, the right derived functor of `G ⋙ F` is the right derived functor of
  `G` followed by `F` applied termwise (`Functor.rightDerivedFunctorCompMapDerivedCategoryIso`,
  weil-conjectures), used in the inverse direction;
- the isomorphism `e : G ⋙ F ≅ Hom(P, -)` induces an isomorphism of right derived functors
  (`Functor.rightDerivedFunctorNatIso`, weil-conjectures).

Composing with the inverse of the component at `Y` of the isomorphism of
`derived_coyoneda_evaluation` gives an isomorphism of abelian groups, and
`addCommGroupIsoToAddEquiv` turns it into the additive equivalence.
