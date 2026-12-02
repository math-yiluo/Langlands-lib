# Laumon's local Fourier transforms

The module implements the `LocalFourier` row of the [design note](../../../notes/henniart/laumon-local-fourier-weil-conjectures-design.md), §1 and §4.5. The source is Laumon (1987), (2.4.1)–(2.4.2) and Définition (2.4.2.3), printed pp. 162–163. The definition takes the degree-one stalk of the vanishing cycles of an unshifted kernel. The coefficient category is the condensed pro-étale realization over `Λ = Profinite.padicAlgClRingObj ℓ`, for `k` finite, `ℓ` prime and `ℓ ≠ char k`. [Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

Laumon fixes one nontrivial additive character `ψ` ((0.2), printed p. 134) and uses it for all three transforms and for the transforms with the two traits exchanged. The definitions here accept any `ψ : AddChar k (PadicAlgCl ℓ)`. Laumon's transforms are the case `ψ ≠ 1`, with the same `ψ` in both directions. An example is `fourierCharacter k ℓ` from `Traits`, `a ↦ ζ^Tr(a)` for a primitive `p`-th root of unity `ζ`, which has Laumon's form `ψ ∘ Tr` and is nontrivial by `fourierCharacter_ne_one`.

## Traits and phases

The source `T` and target `T'` use the henselian end ring `endRing k` from `Traits`, with independent uniformizer coordinates `t` and `t'` on their copies of the ring. The product `localFourierProduct k` is formed over `Spec k` using the constants. Its projection to `T'` is `localFourierChart k`. The generic immersion is `puncturedEndToTrait`. The end field is the localization away from the uniformizer because every field element becomes integral after multiplication by a sufficiently high power of the uniformizer. The open immersion instance follows from this localization.

For each `LocalFourierPhase`, let `U` denote its `domain` and let `κ` denote its `planeMap` to the affine Fourier plane. The open immersion `inclusion` gives the last extension by zero. The plane map uses `endTraitToChart` for a finite coordinate and `puncturedEndToLine` for an infinite coordinate. Their structural maps to `Spec k` agree on `U`, so they define the map into the product.

| Phase and definition | Open `U` | Coordinates `(x,x')` | `xx'` |
|---|---|---|---|
| `(0,∞')`, `localFourierZeroInfinity` | `T × η'` | `(t,1/t')` | `t/t'` |
| `(∞,0')`, `localFourierInfinityZero` | `η × T'` | `(1/t,t')` | `t'/t` |
| `(∞,∞')`, `localFourierInfinityInfinity` | `η × η'` | `(1/t,1/t')` | `1/(tt')` |

## Kernels and stalks

`localFourierInput ℓ V` places the lisse input on `η` in degree zero using `lisseComplex`. For an input complex `C` on `η`, `localFourierKernel` first forms `V_! = Dj_! C` on `T`, where `j : η ↪ T`. On `U` it tensors the pullback of `V_!` with `Lκ^* Lψ(xx')`, using `arithmeticFourierKernel` for the Artin–Schreier factor. It then extends the tensor product by zero to `T ×_k T'`. On the opens with punctured source, the input on `U` is the pullback of `C` via `Lj^* Dj_! ≅ 𝟭`. The open-immersion projection formula identifies the construction with the pullback of `V_!` tensored on the product with the zero-extended Artin–Schreier factor. The kernel has no Fourier shift. In Laumon's chart comparison, placing the lisse input in degree `−1` and then applying the global Fourier shift `[1]` give the two shifts between the local and global kernels.

`localFourierVanishingCycles` applies the `VanishingCycles` construction over the strict target chosen by `endStrictRingHom k`. The closed pair is the section determined by the two residue maps. Its base change `localFourierStrictPoint k` is the geometric point `(s,s̄')` of the strict special fibre. `localFourierStalk` takes degree `1` cohomology there and yields a module over `MonObj.Γ Λ`.

## Action and morphisms

The action and the maps of inputs come from a compatible system of maps on the chosen vanishing cycles. `LocalFourierSystem k` is the type of `S : VanishingCyclesMaps (endStrictRingHom k) (localFourierChart k)` together with a proof of `S.IsSystem`. By `VanishingCyclesMaps.IsFunctorial`, each `Φ(g)` is the third component of a morphism of vanishing-cycles triangles over `Li^* g` and `Ψ(g)`, and `Φ` preserves identities and composition. By `VanishingCyclesMaps.IsEquivariant`, each `φ_σ : L(s_σ)^* Φ(B) ⟶ Φ(B)` is the third component of a morphism of vanishing-cycles triangles whose first two components are `specialFibreAction` and `nearbyCyclesAction`. For `σ = 1`, `φ_1` is the canonical identification `L(s_1)^* Φ(B) ≅ Φ(B)`, `φ_{σσ'}` is the composite of `φ_σ` and the pullback of `φ_{σ'}`, and the family is natural in `B`. In particular, on nonzero vanishing cycles neither `Φ(𝟙)` nor `φ_1` is zero. The other two clauses of `IsSystem` concern coefficient changes and the generic fibre.

`localFourierStalkAction`, and the three named action declarations, apply `φ_σ` of the system to the kernel. They restrict it at the rational closed pair by `rationalPointStalkAction` and take degree `1` cohomology. The acting group is `Gal(endGenericClosure k/endField k)` of the punctured target trait. `localFourierStalkMap` applies `Φ` of the system to the pullback of the kernel map of an input morphism, then takes the stalk at `(s,s̄')` and degree `1` cohomology. The Library states that a compatible system exists on every chart (`VanishingCyclesTriangleStatement`). It does not state that one is unique, so the system is an argument of these definitions, and statements about the transforms quantify over it. The stalks and maps are unbundled, so their definitions need no finiteness, continuity or exactness theorem for vanishing cycles. Bundling them as functors between categories of finite-model representations requires the finiteness and continuity of the stalks.

For the exchanged transforms `(0',∞)`, `(∞',0)` and `(∞',∞)`, designate the dual trait as the source and the original trait as the target. The two trait copies have the same ring presentation and the pairing is symmetric. Each displayed definition then applies with `t` on the new source, `t'` on the new target, and the Galois action on the new target side, as in the final paragraph of Laumon's Définition (2.4.2.3).

## External declarations

The inventory lists the direct constants from weil-conjectures in the types and values of this module's declarations, including elaborated instances and auxiliary declarations. The axiom column uses the dependency collection underlying `#print axioms`. The module's declarations use only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Module | Axioms |
|---|---|---|
| `AddCommGrpCat.monoidalCategory` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalClosed` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalPreadditive` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.symmetricCategory` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteColimits_openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteLimits_openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.LisseSheaf` | `WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromy` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid` | `WeilConjectures.AlgebraicGeometry.InternalSectionTotalComparison` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory` | `WeilConjectures.AlgebraicGeometry.SectionRepresentativeTensorArrow` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal` | `WeilConjectures.AlgebraicGeometry.SectionRepresentativeTensorArrow` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.condensedRingObj` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafBraidedCategory` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafMonoidalCategory` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafMonoidalClosed` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafSymmetricCategory` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.upperStarFromPoint` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineLine` | `WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineLine.isoSpecPolynomial` | `WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineLine.isoSpecPolynomial_inv_over` | `WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineSpacePair._proof_1` | `WeilConjectures.WeilSheaf.Fourier` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.HasFunctorialFlatResolution` | `WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.PreservesKFlatQuasiIso` | `WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.leftDerivedFunctor` | `WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall` | `WeilConjectures.CategoryTheory.InternalSectionTensorComparison` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.braidedCategory` | `WeilConjectures.CategoryTheory.ModuleObjects.Symmetric` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instAbelian` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Limits` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures` | `WeilConjectures.CategoryTheory.ModuleObjects.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instPreadditive` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.monoidalCategory` | `WeilConjectures.CategoryTheory.ModuleObjects.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.monoidalClosed` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.MonObj.Γ` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[]` |
| `CategoryTheory.MonObj.Γ.instCommRing` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.MonObj.Γ.instRing` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Sheaf.monObj_sheafCompose_obj` | `WeilConjectures.CategoryTheory.RingObjects.RingPresheaf` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Sheaf.monoidalPreadditive` | `WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `HasDerivedCategory.ofIsGrothendieckAbelian` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.isCommMonObj_padicAlgClRingObj` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicAlgClCondensedRing` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicAlgClRingObj` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicIntegersRingObj._proof_1` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicIntegersRingObj._proof_2` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules` | `WeilConjectures.Algebra.Homology.RingedCoefficientProjection.RingedCoefficientProjectionDataSupplement` | `[propext, Classical.choice, Quot.sound]` |
| `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules` | `WeilConjectures.Algebra.Homology.RingedCoefficientProjection.RingedCoefficientProjectionDataSupplement` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness.0.AlgebraicGeometry.Scheme.proEtaleSiteSmall` | `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four` | `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` | `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right` | `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools.0.AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration.0.essentiallySmallSelfInstance` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `finiteProperCache11` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange` | `[propext, Classical.choice, Quot.sound]` |
| `finiteProperCache9` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange` | `[propext, Classical.choice, Quot.sound]` |
