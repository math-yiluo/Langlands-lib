# Restriction of the arithmetic Fourier transform to the target traits

`ArithmeticFourierTraitRestrictionStatement` expresses the two Cartesian
restrictions in Laumon (1987), (2.3.2.1)(iii), printed p. 160, and
(2.3.3.1)(iii), printed p. 161. The comparison uses the base change and
nearby-cycles constructions of SGA 7 XIII, (2.1.2.3), printed p. 99, and
(2.1.7.1), printed p. 101.

## Geometry and the two restriction maps

At a finite target point, `finiteFourierTargetTrait` uses the coordinate
`x' = a + t` over a finite extension `κ/k` containing the chosen branch
`a`. Taking `κ = k(a)` gives the trait over the residue field and the
full Galois group of its fraction field. Enlarging `κ` through finite
extensions gives the corresponding unramified subgroups. The chart at
`∞'` is `infiniteFourierTargetTrait`, with `1/x' = t`. The maps
`fourierStrictSourceMap` and `fourierStrictTargetMap` paste the pullback
to the henselian trait with the pullback to the chosen strict trait. For
each projection, `IsPointedFourierStrictTarget` identifies the resulting
strict target map with the strict localization at its geometric special
point. `IsFourierStrictExchange` asserts weak étaleness of both horizontal
arrows and invertibility of the canonical base change map. Both vertical
projections on each chart are proper.

The input `K` is a bounded constructible arithmetic complex. The
restriction works in this generality, which includes the perverse input
of Laumon's local calculations. The extended kernels on `D × A'` and
`D × D'` are the objects constructed in `FourierRealization`. The morphisms
`finiteFourierTraitRestrictionMap` and `infiniteFourierTraitRestrictionMap`
start with the actual arithmetic transform and the compactified transform,
respectively. They identify the ambient realizations with shifted proper
pushforwards, move the Fourier shift `[1]` through pushforward, and apply
`baseChangeMap` to the shifted kernels. The proposition asserts that both
maps are isomorphisms. Where `K` is a local system placed in degree `−1`,
its shift is already included in the input.

`infiniteFourierGenericToLine_comp` identifies the chosen geometric generic
point in the two charts of the dual projective line. Pulling back
`extendedFourierKernelRestrictionIso` along that point gives
`infiniteFourierGenericRestrictionIso`. Its inverse followed by the generic
pullback of the strict restriction map gives
`infiniteFourierGenericRestrictionMap` from the actual affine transform's
generic restriction to the generic restriction of the strict pushforward.

## Compatibilities

The compatibility with specialization is an equation of morphisms from
the special restriction to nearby cycles, using the chosen generic and
special points of the strict target. The exchange must intertwine the
arithmetic descent maps. These maps come from the strict trait automorphism
and its lift to the product with the source, over the identities of the
arithmetic schemes. The two induced actions on specialization use the
same Galois automorphism on the geometric generic field and its residue
automorphism on the special field. The infinity generic comparison also
intertwines the descent from the affine and compactified targets.

For a coefficient map, the two routes through the exchange square agree
via the pullback scalar comparisons and the canonical pushforward mates.
The equation precedes inversion of any pushforward comparison, and
includes both reduction and extension of scalars. The same coefficient
comparison applies on either chart.

## External declarations

The following weil-conjectures declarations are used directly in this module.
Each reports exactly `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`. So does `ArithmeticFourierTraitRestrictionStatement`.

- Geometry: `AlgebraicGeometry.ProjectiveLine`, `AlgebraicGeometry.affineLine`,
  `AlgebraicGeometry.Scheme.overProjectiveLine` and
  `AlgebraicGeometry.Scheme.overProjectiveLineProj` give the relative
  projective line and the compactified projection, with its properness instance
  `AlgebraicGeometry.Scheme.instIsProperLeftOverProjectiveLineProj`.
  `AlgebraicGeometry.affineLine.isoSpecPolynomial` gives the polynomial
  presentation used at a finite target, and
  `AlgebraicGeometry.ProjectiveLine.affineChart` gives the affine target chart
  used in the generic comparison at infinity.
- Compactification: `AlgebraicGeometry.Compactification.Z`,
  `AlgebraicGeometry.Compactification.g`,
  `AlgebraicGeometry.Compactification.overObj`,
  `AlgebraicGeometry.Compactification.overG` and
  `AlgebraicGeometry.Compactification.isProper_overG` give the proper
  projection of the source compactification, including its form over the base
  field.
- Strict localization: `AlgebraicGeometry.Scheme.strictHenselization`,
  `AlgebraicGeometry.Scheme.strictLocalization`,
  `AlgebraicGeometry.Scheme.strictLocalizationToBase` and
  `AlgebraicGeometry.Scheme.strictHenselizationEval` present the pointed strict
  localization.
- Coefficients: `Profinite.padicAlgClRingObj`,
  `Profinite.padicAlgClCondensedRing`, `Profinite.isCommMonObj_padicAlgClRingObj`,
  `AlgebraicGeometry.ProEtale.condensedRingObj`,
  `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj` and
  `AlgebraicGeometry.ProEtale.coefficientMap` give the coefficient rings and the
  scalar changes. `AlgebraicGeometry.ProEtale.BoundedConstructible` is the
  category written `Dᵇc` in the two kernel definitions, and
  `AlgebraicGeometry.ProEtale.boundedConstructible` is the corresponding object
  property of the ambient derived category, with
  `AlgebraicGeometry.ProEtale.CondensedRing.isStableUnderShift_boundedConstructible`.
- Derived functors: `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` and
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` are the underived functors
  in the notation for pullback and pushforward.
  `CategoryTheory.Functor.leftDerivedFunctor` (the notation `L(F)`) and
  `CategoryTheory.Functor.rightDerivedFunctor` (the notation `R(F)`) derive them.
  The module also uses `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar`,
  `AlgebraicGeometry.ProEtale.CondensedRing.commShift_rightDerivedLowerStar`,
  `CategoryTheory.Functor.PreservesKFlatQuasiIso`,
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`,
  `CategoryTheory.Abelian.HasKInjectiveResolutions` and
  `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian`.
  The prelude selects the instance `HasDerivedCategory.ofIsGrothendieckAbelian`
  locally with priority 20000, and every derived category of the module uses it.
- Comparisons: `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`,
  `AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison` and
  `AlgebraicGeometry.ProEtale.CondensedRing.baseChangeMap` give the comparisons
  of pullbacks and pushforwards on the ambient derived categories.
  `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleLowerStarOfIsProper`,
  `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleLowerStarOfIsProperCompatibility`,
  `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleUpperStar` and
  `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleUpperStarCompatibility`
  connect the proper pushforward and the affine restriction to the ambient
  categories.
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso`,
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom`,
  `CategoryTheory.Mod.extendScalars`, `CategoryTheory.Mod.instAdditiveExtendScalars`,
  `CategoryTheory.Mod.preservesKFlatQuasiIso`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules` and
  `AlgebraicGeometry.ProEtale.QuotientChange.extension` give the coefficient
  comparisons.
- Nearby cycles: `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.mk`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles` and
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.pullbackExchange`
  give the target model action and its exchange on nearby cycles.
- Instances found by elaboration for the monoidal, abelian and sheaf structures of
  the coefficient categories:
  `AddCommGrpCat.hasFunctorialFlatResolution`, `AddCommGrpCat.monoidalCategory`,
  `AddCommGrpCat.monoidalClosed`, `AddCommGrpCat.monoidalPreadditive`,
  `AddCommGrpCat.symmetricCategory`,
  `CategoryTheory.BraidedCategory.preservesColimitsOfShape_flip_curriedTensor_obj`,
  `CategoryTheory.Mod.braidedCategory`, `CategoryTheory.Mod.hasExactColimitsOfShape_int`,
  `CategoryTheory.Mod.hasFunctorialFlatResolution`, `CategoryTheory.Mod.instAbelian`,
  `CategoryTheory.Mod.instPreadditive`,
  `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures`,
  `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures`,
  `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`,
  `CategoryTheory.Mod.monoidalCategory`, `CategoryTheory.Mod.monoidalClosed`,
  `CategoryTheory.Sheaf.monObj_sheafCompose_obj`,
  `CategoryTheory.Sheaf.monoidalPreadditive`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`,
  `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology`,
  `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`,
  `AlgebraicGeometry.ProEtale.hasFunctorialFlatResolution_sheaf`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`,
  `AlgebraicGeometry.ProEtale.sheafBraidedCategory`,
  `AlgebraicGeometry.ProEtale.sheafSymmetricCategory`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalClosed`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck`,
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`,
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`,
  `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules`,
  `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`,
  `finiteProperCache9` and `finiteProperCache11`.
- Private instances found by elaboration, grouped by defining module. Lean
  records each one under the name `_private.<module>.0.<name>`.
  - `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` and
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential`.
  - `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`:
    `AlgebraicGeometry.Scheme.proEtaleSiteSmall`.
  - `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`:
    `AlgebraicGeometry.ProEtale.QuotientChange.extension_kflat`,
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four`,
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` and
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`:
    `AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`:
    `essentiallySmallSelfInstance`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers`.
- Auxiliary proofs that Lean generated in weil-conjectures modules, listed by
  parent declaration and suffix:
  `Profinite.padicIntegersRingObj._proof_1`,
  `Profinite.padicIntegersRingObj._proof_2`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2`,
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid._proof_1`,
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid._proof_2`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2`,
  `AlgebraicGeometry.ProEtale.QuotientChange.extension._proof_1`,
  `AlgebraicGeometry.ProEtale.QuotientChange.extension._proof_2`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5`,
  `AlgebraicGeometry.ProEtale.coefficientMap._proof_1` and
  `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`.
  The parents `Profinite.padicIntegersRingObj` and
  `AlgebraicGeometry.ProEtale.pointLowerStar` are not themselves used directly.

`CategoryTheory.Mod` itself is the Mathlib category of module objects.

As in `FourierRealization`, the module switches off the weil-conjectures
instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric`. For that monoidal structure on abelian
sheaves `Profinite.padicAlgClRingObj ℓ` is not a ring object. It also switches off
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, whose morphisms lie in
another universe. No term of the module uses these three instances. The module
asserts that the canonical base change maps are invertible and does not use the
weil-conjectures theorem
`AlgebraicGeometry.ProEtale.CondensedRing.isIso_baseChangeMap_of_weaklyEtale`.

`fourierStrictRestrictionIsPullback` identifies the Cartesian square obtained by pasting the two pullbacks defining the strict restriction.
