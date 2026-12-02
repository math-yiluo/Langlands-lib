# Morphisms from the regular module into a restriction of scalars

The module `Langlands.Correspondence.Laumon.RegularHomComap` compares morphisms out of the regular
module in degree zero before and after a change of coefficients, in the derived categories of
module objects on the pro-étale site of a scheme.

## Notation

`Λ` and `Λ'` are commutative ring objects of condensed abelian groups, `a : Λ ⟶ Λ'` a morphism of
ring objects (`IsMonHom a`), and `X` a scheme. `Λ_X = condensedRingObj Λ X` is the coefficient
ring object on `X_proét` and `coefficientMap a X : Λ_X ⟶ Λ'_X` the induced map (weil-conjectures).
`R_X[0]` denotes the regular module `Mod.regular Λ_X` placed in degree zero
(`DerivedCategory.singleFunctor _ 0`). `L(a^*)` is the left derived functor of the extension of
scalars `Mod.extendScalars (coefficientMap a X)` and `a_*` the restriction of scalars
`Mod.comap (coefficientMap a X)` applied termwise (`mapDerivedCategory`).

## Declarations

- `Langlands.Henniart.Laumon.isCommMonObj_condensedRingObj_symmetric`: `Λ_X` is commutative for
  the braiding underlying the symmetric monoidal structure `sheafSymmetricCategory` of abelian
  sheaves on `X_proét`. The weil-conjectures instance `isCommMonObj_condensedRingObj` is stated
  for the braided structure `sheafBraidedCategory`, which instance search does not identify with
  the braiding underlying `sheafSymmetricCategory`; the derived adjunction between extension and
  restriction of scalars needs commutativity for the latter. The module uses this theorem as a
  local instance.
- `Langlands.Henniart.Laumon.leftDerivedExtendScalarsSingleRegularIso`: an isomorphism
  `L(a^*)(Λ_X[0]) ≅ Λ'_X[0]`.
- `Langlands.Henniart.Laumon.homSingleRegularComapEquiv`: for every complex `W` of
  `Λ'_X`-modules, a bijection between morphisms `Λ_X[0] ⟶ a_* W` and morphisms `Λ'_X[0] ⟶ W`.
- `Langlands.Henniart.Laumon.finite_hom_shift_singleRegular_comap`: if the sets of morphisms
  `Λ'_X[0] ⟶ W[j]` are finite for all integers `j`, then for every integer `b` the set of
  morphisms `Λ_X[0][b] ⟶ a_* W` is finite.

## Proofs

`isCommMonObj_condensedRingObj_symmetric`. The commutativity equation of
`isCommMonObj_condensedRingObj Λ X` is accepted as the equation for the braiding of the symmetric
structure, the two braidings being equal by definition.

`leftDerivedExtendScalarsSingleRegularIso`. The regular module is the monoidal unit of the category
of module objects, hence flat (`ObjectProperty.prop_unit`, flatness being a monoidal property). On
a flat object in degree zero the left derived functor is computed by the functor itself
(weil-conjectures `Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`), and the extension of
scalars of the regular module is the regular module (weil-conjectures
`Mod.extendScalarsObjRegularIso`).

`homSingleRegularComapEquiv`. The weil-conjectures adjunction
`Mod.derivedExtendMapDerivedCategoryAdjunction` between `L(a^*)` and `a_*` gives a bijection
between morphisms `Λ_X[0] ⟶ a_* W` and morphisms `L(a^*)(Λ_X[0]) ⟶ W`; composing with the
previous isomorphism gives the statement.

`finite_hom_shift_singleRegular_comap`. Morphisms `Λ_X[0][b] ⟶ a_* W` correspond, through the
shift equivalence, to morphisms `Λ_X[0] ⟶ (a_* W)[-b]`; `a_*` commutes with shifts
(`commShiftIso`), so these are morphisms `Λ_X[0] ⟶ a_* (W[-b])`, which by the previous bijection
are morphisms `Λ'_X[0] ⟶ W[-b]`. The last set is finite by hypothesis.
