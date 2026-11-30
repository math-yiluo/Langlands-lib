# The direct-image comparison for a change of coefficients

Module `Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`, namespace
`AlgebraicGeometry.ProEtale.CondensedRing`. It holds general facts about the comparison maps of
weil-conjectures between derived pushforwards and derived extensions of scalars on the
pro-étale site. They are not specific to nearby cycles.

## Notation

Let `a : Λ ⟶ Λ'` be a map of commutative condensed rings (`IsMonHom a`), let `f : X ⟶ Y` be a
morphism of schemes, and let `T_a = L(Mod.extendScalars (coefficientMap a -))` be the derived
extension of scalars. weil-conjectures has two comparisons of this kind.

- For any coefficient change, `derivedUpperStarExtendScalarsIso a f : Lf* ⋙ T_a ≅ T_a ⋙ Lf*`
  (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPull`) is the pullback isomorphism.
  The push comparison `derivedUpperStarExtendScalarsPushHom a f : Rf_*^Λ ⋙ T_a^Y ⟶ T_a^X ⋙
  Rf_*^{Λ'}` (`SixFunctors.ProEtale.ModuleObject.NonFlatPullCube`) is the mate of the inverse of
  this pullback isomorphism under the adjunctions `Lf* ⊣ Rf_*` for `Λ` and for `Λ'`.
- For a flat coefficient change (`T_a` underived preserves finite limits), `derivedPullIso a f`
  and `derivedPushHom a f` (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients`) are
  built from the restriction of scalars and the adjunction `T_a ⊣ Res`.
  `derivedPushHom_eq_mateEquiv` (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate`)
  shows that `derivedPushHom a f` is the mate of the inverse of `derivedPullIso a f`.

The weil-conjectures invertibility theorems for rationalization are stated for the flat maps,
while the nearby-cycle comparisons are built from the general ones. This module identifies the
two and transports the invertibility theorems.

## Statements

- `twoSquare_eq_of_mateEquiv_eq_of_unit` (category theory). Let `adj₁ : L₁ ⊣ R₁` and
  `adj₂ : L₂ ⊣ R₂`, and let `α, α' : G ⋙ L₂ ⟶ L₁ ⋙ H` be squares. Suppose that the mate of `α`
  is `β : R₁ ⋙ G ⟶ H ⋙ R₂`, and that `α'` satisfies the unit identity
  `G(η₁ c) ≫ β (L₁ c) = η₂ (G c) ≫ R₂(α' c)` for every `c`. Then `α' = α`.
- `derivedUpperStarExtendScalarsIso_eq_derivedPullIso`. For a flat coefficient change,
  `derivedUpperStarExtendScalarsIso a f = derivedPullIso a f`.
- `derivedPushHom_eq_derivedUpperStarExtendScalarsPushHom`. For a flat coefficient change,
  `derivedPushHom a f = derivedUpperStarExtendScalarsPushHom a f`.
- `isIso_derivedUpperStarExtendScalarsPushHom_app_of_isIso`. If `derivedPushHom a f` is
  invertible at `K`, then so is `derivedUpperStarExtendScalarsPushHom a f`.
- `derivedUpperStarExtendScalarsPushHom_integersModPow`. For a subfield `E` of `ℚ̄_ℓ`, `n : ℕ`,
  and the reduction `Profinite.padicIntegersRingObjToIntegersModPow ℓ E n : 𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`,
  the general comparison equals the weil-conjectures map
  `derivedLowerStarIntegersModPowReduction ℓ E n f`.
- `isIso_derivedUpperStarExtendScalarsPushHom_integersModPow`. For the same reduction, the
  general comparison is invertible, for every morphism `f` and every complex.
- `isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE` and
  `isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`.
  Let `L` be a finite extension of `ℚ_ℓ` in `ℚ̄_ℓ` (`PadicAlgCl.FiniteIntermediateField ℓ`) and
  let `f` be quasi-compact and quasi-separated. Then the general comparison is invertible at
  every bounded below complex (`K.IsGE n`). The first theorem is for `𝒪_L ⟶ L`
  (`padicIntegersRingObjToContinuousMapRingObj ℓ L`). The second is for `L ⟶ ℚ̄_ℓ`
  (`Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L`).

## Proofs

`twoSquare_eq_of_mateEquiv_eq_of_unit`. Write `α` as the inverse mate of `β`. At each object
`c`, both components are maps `L₂ (G c) ⟶ H (L₁ c)`, so it suffices to compare their transposes
under `adj₂.homEquiv`, which are maps `G c ⟶ R₂ (H (L₁ c))`. The transpose of a component is the
unit `η₂ (G c)` followed by `R₂` of the component (`Adjunction.homEquiv_unit`). For `α'` this is
the right side of the hypothesis. For `α` it is the left side, by Mathlib's
`unit_mateEquiv_symm`.

`derivedUpperStarExtendScalarsIso_eq_derivedPullIso`. Apply the previous lemma with
`adj₁, adj₂` the derived adjunctions `T_a ⊣ Res` on `Y` and on `X`, with `α` the hom of
`derivedPullIso a f` and `α'` the hom of `derivedUpperStarExtendScalarsIso a f`. The mate of `α`
is the hom of `derivedComapLeftDerivedUpperStarIso a f`, by `mateEquiv_derivedPullIso_hom`
(`ChangeOfCoefficientsMate`). The unit identity for `α'` is the weil-conjectures theorem
`upperStar_map_unit_comp_derivedComapLeftDerivedUpperStarIso_hom_app`
(`SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullUnit`), which holds for every
coefficient change. Two isomorphisms with equal homs are equal (`Iso.ext`).

`derivedPushHom_eq_derivedUpperStarExtendScalarsPushHom`. Rewrite `derivedPushHom` with
`derivedPushHom_eq_mateEquiv` and `derivedPullIso` with the previous theorem. Both sides are then
the mate of the same inverse, by definition. The invertibility transfer
`isIso_derivedUpperStarExtendScalarsPushHom_app_of_isIso` rewrites with this equality.

`derivedUpperStarExtendScalarsPushHom_integersModPow` holds by `rfl`. Both maps are the mate,
under the same adjunctions, of the inverse of the same isomorphism:
`integersModPowReductionUpperStarIso ℓ E n f`
(`SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReduction`) is defined as
`derivedUpperStarExtendScalarsIso` for the reduction. The invertibility is then
`isIso_derivedLowerStarIntegersModPowReduction`
(`SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible`).

The two rational statements apply the transfer to
`isIso_derivedPushHom_app_padicIntegers_of_isGE`
(`SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso`) and
`isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
(`SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite`). Both maps are flat coefficient
changes, so their instances `PreservesFiniteLimits` are found by instance search.

## Elaboration

The module imports `Langlands.MathlibBase` together with modules of weil-conjectures. Like every
Library module whose import closure contains weil-conjectures, it does not import `Mathlib` whole
(`Langlands/MathlibBase.md`). It removes the weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` (`attribute [-instance]`). With them, instance search does
not find the ring structure `MonObj (condensedRingObj Λ X)` of the flat section. It also gives the
weil-conjectures instance `HasDerivedCategory.ofIsGrothendieckAbelian` local priority, as the
statement module `Langlands.Correspondence.Laumon.NearbyCycleCoefficients` does.

## Provenance

These are internal comparison lemmas. The maps are those of weil-conjectures at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`, and the identification uses only the uniqueness
of mates (Mathlib, `Mathlib.CategoryTheory.Adjunction.Mates`). For each of the eight theorems of
this module, `#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
