# The arithmetic specialization triangle on the origin trait

`TraitSpecializationTriangleStatement` is the `TraitSpecialization` row of the [design note](../../../notes/henniart/laumon-local-fourier-weil-conjectures-design.md), §4.5. SGA 7 XIII (1.4.2)–(1.4.2.2), printed pp. 97–98, describes the vanishing complex as the cone of equivariant specialization. In (2.1.1)–(2.1.2), printed pp. 98–100, the specialization uses the pullback of the special fibre and the nearby cycles over the geometric generic point. For the identity of a henselian trait, Fu (2014), Lemma 4.1, printed pp. 112–113, uses this description to form the arithmetic specialization triangle on the trait itself. [SGA 7 II](https://link.springer.com/book/10.1007/BFb0060505), [Fu 2014](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf)

## Arithmetic triangle

Let `T = Spec (endRing k)` be the origin trait, with generic immersion `j`, rational closed point `i` and structure map `b : T → Spec k`. For a bounded constructible complex `K` on `T`, the first term is `Lb^* Li^* K`, the pullback of the arithmetic closed fibre. Its restriction to the geometric generic point has the action on the closed fibre inflated along the residue map. The specialization map there has target `K` at the geometric generic point, with its given action of `Gal(endGenericClosure k/endField k)`. Fu's third term is the generic extension by zero of the cone of this specialization, where the cone is taken with the arithmetic action.

The constructions work in the condensed pro-étale derived categories. `traitSectionsRestriction` is `Rb_* K → Li^* K`, given by applying `Li^*` to the counit of `Lb^* ⊣ Rb_*` and using `i ≫ b = 𝟙`. The comparison with the closed fibre comes from evaluating sections over the pointed unramified neighbourhoods of the closed point on the strict henselization, as in the identification of the closed-fibre complex in SGA 7 XIII (2.1.2). The map therefore keeps the residue action. `traitSpecializationMap` is the adjoint of the inverse restriction. The construction is stated over `Λ = Profinite.padicAlgClRingObj ℓ` for `k` finite and `ℓ` prime to `char k`. The original torsion model description is Fu's description on the complexes over all quotients of the coefficient integers by powers of the uniformizer.

`traitSpecializationCone` uses the chosen distinguished cone on the specialization map. The generic restriction of this cone is `traitSpecializationGenericCone`, denoted `C`. `traitSpecializationExtension` maps `Dj_! C` into the cone via the open-immersion counit, using the identification of the derived pullback with the derived-category map of the exact open pullback. The statement asserts invertibility of the sections restriction and of this extension map. The latter is the open–closed localization of the specialization cone, whose closed restriction vanishes. Transport along the counit gives `traitSpecializationTriangle` with vertices `Lb^* Li^* K`, `K` and `Dj_! C`.

## Restrictions and equivariance

`IsTraitSpecializationTriangle` asserts distinguishedness, identifies the first arrow on the closed fibre with the identity via `traitClosedPullbackIso`, and asserts bounded constructibility of `C`. It uses the chosen strict trait `endStrictRingHom k` on the identity chart of `T`. There specialization is invertible for the closed-fibre pullback. Consequently, by naturality of `nearbySpecialization`, the generic restriction of the first arrow is the specialization from the closed fibre of `K`. The final two clauses compare `Φ_id(K)` to `Φ_id(Dj_! C)` by the quotient map, and `Ψ_id(Dj_! C)` to `Φ_id(Dj_! C)` by the second arrow of the vanishing triangle, both invertibly. The clause `IsTraitGenericFibreComparison` described below identifies the stalk of `Ψ_id(Dj_! C)` at the closed point with the geometric generic fibre of `C`. The system of vanishing-cycles maps gives equivariance of these comparisons, including the residue action in the specialization arrow.

The statement chooses one compatible vanishing-cycles system for the identity chart. For every bounded constructible `D` on `η` it asserts `IsTraitGenericFibreComparison D`. For every bounded constructible `K`, it asserts the two invertibilities and `IsTraitSpecializationTriangle`. Its naturality clause `IsTraitSpecializationNatural` says that a morphism `g` of complexes with the two invertibilities extends to a map of triangles over `Lb^* Li^*(g)` and `g`. It uses the arithmetic morphisms of complexes themselves. This lets the generic complex serve as the input to the unshifted local Fourier kernel on the source side, independently of the global Fourier shift `[1]`.

## The geometric generic fibre

Let `M = traitNearbyModel` be the nearby-cycles model of the identity chart of `T` over the strict trait `S^nr = Spec (endStrictRing k)`, with `Ω = endGenericClosure k`. Its geometric generic fibre `traitNearbyGeneric` is a base change of the identity of `T`, so its projection to `Spec Ω` is an isomorphism. `traitGeometricGenericPoint`, written `γ`, maps it to `η` through `Spec Ω → Spec (endField k)`. `traitGeometricGenericPoint_comp` shows that `γ` followed by `j` is `ε` followed by the chart projection. It uses `traitNearbyModel_ε_projection_id`, which computes `ε` followed by the projection on the identity chart of any trait through the generic point of the strict trait, by composing two pullback squares. The automorphism `traitNearbyGenericGalois` of `σ` lies over `η` (`traitNearbyGenericGalois_geometricGenericPoint`).

For a complex `D` on `η`, `traitGenericFibreComplex` is the coefficient complex of derived sections of `Lγ^* D` on the geometric generic fibre, that is `RΓ(η̄, D)`. `traitGenericFibreAction` lets `σ` act by pullback along `traitNearbyGenericGalois`, in the same way that `pointStalkAction` acts on stalks. `traitGenericFibreUnit` is the map `Lγ^* D → Lε^*(Dj_! D)^nr`, given by the unit `D → Lj^* Dj_! D` and the factorization of `γ ≫ j` through `ε`. `traitNearbySectionsRestriction` restricts derived sections of `P = Lε^* B^nr` on the geometric generic fibre to the stalk of `Ψ_id(B) = Li^* Rj_* P` at the rational closed point `traitStrictClosedPoint`. These sections are the derived sections of `Rj_* P` on `S^nr`. The map uses the unit of the pullback–pushforward adjunction for that point and the composition isomorphisms of the derived pushforwards to `Spec ℤ`. `traitGenericFibreComparison` composes the two maps.

`IsTraitGenericFibreComparison D` asserts that the comparison is invertible and intertwines `traitGenericFibreAction` with `rationalNearbyStalkAction` of `Dj_! D` for every `σ` in `Gal(endGenericClosure k/endField k)`. The statement asserts it for every bounded constructible `D` on `η`. The trait `S^nr` is strictly henselian, so derived sections of `Rj_* P` on it agree with the stalk at its closed point. The geometric generic fibre is `Spec Ω`, and `Lγ^* D` is the restriction of `Lε^*(Dj_! D)^nr`. Both actions are pullbacks along the automorphisms induced by `σ`. Fu (2014), Lemma 4.1, printed p. 112, identifies the nearby complex at the geometric special point with the geometric generic fibre and its Galois action in this way. In the Library, `StrictNearbyStalkFormulaStatement` states the strict-local formula for finite coefficients. The clause here states the identity-chart case with the coefficients `Λ` of this module.

Applied to the generic cone `C`, this clause and the comparisons of `IsTraitSpecializationTriangle` identify `Φ_id(K)` at the closed point with `RΓ(η̄, C)` and its action of `Gal(endGenericClosure k/endField k)`. So `C` is the arithmetic identity vanishing cycles `RΦ_id(K)` on `η`, and the triangle is `Lb^* Li^* K → K → Dj_! RΦ_id(K) →`.

## External declarations

The inventory lists the direct constants from weil-conjectures in the types and values of this module's declarations, including elaborated instances and auxiliary declarations. The axiom column uses the dependency collection underlying `#print axioms`. The module's declarations use only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Module | Axioms |
|---|---|---|
| `AddCommGrpCat.hasFunctorialFlatResolution` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalCategory` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalClosed` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalPreadditive` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.symmetricCategory` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.generic` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.i` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.j` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.total` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.ε` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingCoefficientSections` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_2` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_3` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_6` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_9` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.derivedOpenImmersionLowerShriekUpperStarAdjunction` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerShriek` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq` | `WeilConjectures.SixFunctors.NearbyCycles.HomComp` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarId` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionLowerShriek` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteColimits_openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteColimits_upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteLimits_openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteLimits_upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.rightDerivedLowerStarComp` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerStarComp` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid` | `WeilConjectures.AlgebraicGeometry.InternalSectionTotalComparison` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory` | `WeilConjectures.AlgebraicGeometry.SectionRepresentativeTensorArrow` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.comp_toSpecZ` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.condensedRingObj` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.hasFunctorialFlatResolution_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution` | `[propext, Classical.choice, Quot.sound]` |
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
| `AlgebraicGeometry.ProEtale.specZ` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.toSpecZ` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.upperStarFromPoint` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.HasFunctorialFlatResolution` | `WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.HasKInjectiveResolutions` | `WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.BraidedCategory.preservesColimitsOfShape_flip_curriedTensor_obj` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Braided.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.PreservesKFlatQuasiIso` | `WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.leftDerivedFunctor` | `WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.rightDerivedFunctor` | `WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall` | `WeilConjectures.CategoryTheory.InternalSectionTensorComparison` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.braidedCategory` | `WeilConjectures.CategoryTheory.ModuleObjects.Symmetric` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.hasExactColimitsOfShape_int` | `WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalars` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.hasFunctorialFlatResolution` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instAbelian` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Limits` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures` | `WeilConjectures.CategoryTheory.ModuleObjects.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instPreadditive` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instPreservesFiniteColimitsTensorLeft_weilConjectures` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.monoidalCategory` | `WeilConjectures.CategoryTheory.ModuleObjects.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.monoidalClosed` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.regularEndRingHom` | `WeilConjectures.CategoryTheory.ModuleObjects.RegularEnd` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.MonObj.Γ` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[]` |
| `CategoryTheory.MonObj.Γ.instCommRing` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.MonObj.Γ.instRing` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Sheaf.monObj_sheafCompose_obj` | `WeilConjectures.CategoryTheory.RingObjects.RingPresheaf` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Sheaf.monoidalPreadditive` | `WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `HasDerivedCategory.ofIsGrothendieckAbelian` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `ModuleCat.isGrothendieckAbelian_of_commRing` | `WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB` | `[propext, Classical.choice, Quot.sound]` |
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
