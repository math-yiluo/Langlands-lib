# The derived unit at an object whose image is acyclic

Module `Langlands.CategoryTheory.DerivedAdjunctionUnitSingle`, namespace
`Langlands.Adjunction`.

## The statement

Let \(C\) and \(D\) be abelian categories with derived categories, where \(D\) has enough
injectives, injective resolutions and K-injective resolutions. Let `adj : L ⊣ R` be an
adjunction of additive functors \(L : C \to D\), \(R : D \to C\) with \(L\) exact, with unit
\(\eta\). Write \(J\) for the functor `L.mapDerivedCategory` induced by \(L\) on unbounded
derived categories and \(RR\) for the total right derived functor `R.rightDerivedFunctor`; the
adjunction \(J \dashv RR\) is `adj.mapDerivedCategoryRightDerivedAdjunction` of weil-conjectures
(`WeilConjectures/CategoryTheory/DerivedCategory/RightDerivedFunctor/Adjunction.lean`).

`unitIsoLocus_mapDerivedCategoryRightDerivedAdjunction_singleFunctor adj X hX hLX` states: let
\(X\) be an object of \(C\) such that

- \(\eta_X : X \to R(L X)\) is an isomorphism (`hX : unitIsoLocus adj X`, see
  `Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso`), and
- \(L X\) is \(R\)-acyclic (`hLX : R.rightAcyclic (L.obj X)`, weil-conjectures'
  `Functor.rightAcyclic`: \(R^q R(L X) = 0\) for all \(q > 0\), for the classical right derived
  functors `Functor.rightDerived`).

Then the unit of \(J \dashv RR\) is an isomorphism at \(X[0]\), the object \(X\) placed in
degree \(0\) (`(DerivedCategory.singleFunctor C 0).obj X`); that is, \(X[0]\) satisfies
`unitIsoLocus adj.mapDerivedCategoryRightDerivedAdjunction`.

This is the familiar fact that a derived functor may be computed on an acyclic object: under the
two hypotheses, \(RR(J(X[0])) = RR(L X[0])\) is \(R(L X)[0] \cong X[0]\).

## The proof

Let \(K\) be the cochain complex \(X\) placed in degree \(0\)
(`(CochainComplex.singleFunctor C 0).obj X`) and \(Y\) its image in the homotopy category, so that
\(X[0] \cong Q_h(Y)\) for the localization functor \(Q_h\) of the homotopy category
(`DerivedCategory.singleFunctorIsoCompQ`, `DerivedCategory.quotientCompQhIso`); invertibility
of the unit transfers along this isomorphism (`NatTrans.isIso_app_iff_of_iso`).

The adjunction \(J \dashv RR\) is Mathlib's `Adjunction.derived` of the adjunction
`adj.mapHomotopyCategory` on homotopy categories, built from the isomorphism
\(\alpha : J \circ Q_h \cong Q_h \circ L\) (`L.mapDerivedCategoryFactorsh`) and the natural
transformation \(\beta : Q_h \circ R \to RR \circ Q_h\) (`R.rightDerivedFunctorUnit`). Mathlib's
`Adjunction.derivedη_fac_app` gives, writing \(\eta^{h}\) for the unit on homotopy categories
and \(\eta^{\mathrm{der}}\) for the unit of \(J \dashv RR\),

\[ RR(\alpha_Y) \circ \eta^{\mathrm{der}}_{Q_h Y} = \beta_{L Y} \circ Q_h(\eta^{h}_Y) . \]

The right-hand side is an isomorphism:

- \(\eta^h_Y\) is the image of the unit at \(K\) of `adj.mapHomologicalComplex`
  (`Adjunction.mapHomotopyCategory_unit_app_quotient`, weil-conjectures
  `WeilConjectures/CategoryTheory/HomotopyCategory/Adjunction.lean`). That unit is an
  isomorphism of complexes: in degree \(0\) it is \(\eta_X\) up to the identification
  `HomologicalComplex.singleObjXSelf`, and in every other degree it is a morphism between zero
  objects.
- \(\beta_{L Y}\) is an isomorphism because the complex \(L(K)\) is zero in negative degrees and
  consists of \(R\)-acyclic objects: \(L X\) in degree \(0\) (acyclicity transfers along
  isomorphisms) and zero objects elsewhere. This is weil-conjectures'
  `Functor.isIso_rightDerivedFunctorUnit_app_of_isStrictlyGE`
  (`WeilConjectures/CategoryTheory/DerivedCategory/LeftDerivedFunctor/MapDerivedCategoryProjectionFlat.lean`),
  whose hypothesis that \(R\) preserve finite limits holds because \(R\) is a right adjoint.

Since \(RR(\alpha_Y)\) is an isomorphism, so is \(\eta^{\mathrm{der}}_{Q_h Y}\)
(`IsIso.of_isIso_comp_right`).

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
