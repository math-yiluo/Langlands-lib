# The ambient λ-adic realization is concentrated in degree zero

This module proves two auxiliary facts about the ambient realization
`Langlands.Geometry.LambdaAdicRealization.ambientRealization` of
`Langlands.Geometry.LambdaAdicRealization`. The modules
`Langlands.Geometry.LambdaAdicStalkOffZero` and
`Langlands.Geometry.LambdaAdicCohomologyNegative` use them. All declarations
are in the namespace `Langlands.Geometry.LambdaAdicRealization`. As in
`LambdaAdicRealization`, the derived categories of module objects on the
pro-étale site are the localizations
`HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2}`, installed
as a local instance.

## Declarations

* `preservesFiniteLimits_extendScalars_rationalizationMap P X` (instance).
  Extension of scalars `Mod.extendScalars (rationalizationMap P X)` preserves
  finite limits, so it is exact. This is extension of scalars along the
  coefficient change from the integral coefficients `integralRing P X`
  (the condensed ring \(\underline{\mathcal O_E}\) pulled back to
  \(X_{\text{proét}}\), with `E = P.stage`) to the rational coefficients
  `rationalRing ℓ X` (\(\underline{\overline{\mathbb Q}_\ell}\) pulled back).
* `ambientRealizationIsoSingle P X M`. An isomorphism from
  `(ambientRealization P X).obj M` to the object
  `(DerivedCategory.singleFunctor _ 0).obj ((Mod.extendScalars (rationalizationMap P X)).obj ((integralLimit P X).obj M))`.
  For every tower `M` of étale sheaves of `𝒪`-modules, the realization is
  the plain scalar extension of the integral limit placed in degree zero.
* `shiftedUnitIso k n`. An isomorphism (the identity) from the shifted unit
  `ProEtale.CondensedRing.shiftedUnit ℓ k n` of the derived category of the
  point `Spec k` to the unit module `𝟙_ (PointMod ℓ k)`, placed in degree zero
  and shifted by `n`.
* `isZero_gradedHom_of_subsingleton k n K h`. For `K` in the derived category
  of the point, the graded piece `(gradedHom ℓ k n).obj K` is zero if the
  morphisms from the unit in degree zero to `K⟦-n⟧` form a subsingleton.

## Proofs

**Exactness.** `rationalizationMap P X` is `ProEtale.coefficientMap
P.condensedMap X`, and `P.condensedMap` is the composite
\(\underline{\mathcal O_E}\to\underline E\to\underline{\overline{\mathbb Q}_\ell}\).
By `ProEtale.coefficientMap_comp` the coefficient change is the composite of
two coefficient changes:

* `ProEtale.padicIntegersToPadicSubfield X ℓ E`, along which extension of
  scalars is exact by the Weil conjectures package's instance
  `ProEtale.preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield`.
  There \(E_X\) is the sequential colimit of multiplication by \(\ell\) on
  \(\mathcal O_{E,X}\).
* `ProEtale.padicSubfieldRingObjToPadicAlgCl X ℓ E`, along which extension of
  scalars is exact by the package's instance
  `ProEtale.CondensedRing.preservesFiniteLimits_extendScalars_padicSubfieldRingObjToPadicAlgCl`.
  There \(\overline{\mathbb Q}_{\ell,X}\) is a filtered colimit of finite free
  \(E_X\)-modules.

`Mod.extendScalarsCompIsoOfEq` identifies the composite of the two extensions
of scalars with the extension along `rationalizationMap P X`, and
`preservesFiniteLimits_of_natIso` transfers exactness along that isomorphism.

**Degree zero.** For an exact functor `F`, the package's
`Functor.leftDerivedFunctorIsoMapDerivedCategory` identifies the total left
derived functor `F.leftDerivedFunctor` with the termwise functor
`F.mapDerivedCategory`. Mathlib's `Functor.mapDerivedCategorySingleFunctor 0`
says that the termwise functor commutes with placing an object in degree zero.
`ambientRealization P X` is `integralLimit P X ⋙ DerivedCategory.singleFunctor
_ 0 ⋙ F.leftDerivedFunctor`, so composing these two isomorphisms for
`F = Mod.extendScalars (rationalizationMap P X)` gives
`ambientRealizationIsoSingle`.

**Graded pieces.** `shiftedUnit ℓ k n` is `(𝟙_ _)⟦n⟧`, and the unit of the
derived category of the point is by definition the unit complex, which is the
unit module in degree zero. So `shiftedUnitIso` is `Iso.refl`. The carrier of
`(gradedHom ℓ k n).obj K` is `shiftedUnit ℓ k n ⟶ K`. `Iso.homCongr` and the
adjunction of the shift equivalence `shiftEquiv _ n` turn it into the type of
morphisms from the unit in degree zero to `K⟦-n⟧`. A module with a
subsingleton carrier is zero (`ModuleCat.isZero_of_subsingleton`).

## Mathematical origin

Bhatt and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`), describe \(E_X\) as
\(\mathcal O_{E,X}[\ell^{-1}]\) (Lemma 6.8.2(2)). They pass from a lisse
\(\mathcal O_E\)-sheaf \(M\) to the lisse \(E\)-sheaf \(M[\ell^{-1}]\)
(Proposition 6.8.4(4)). Inverting \(\ell\) is a filtered colimit, hence
exact, so this passage needs no derived functor. This module proves the
corresponding fact for the coefficient change from \(\mathcal O_E\) to
\(\overline{\mathbb Q}_\ell\) used by `ambientRealization`. It holds for the
inverse limit of any tower, and the proof uses no local freeness of that
limit.
