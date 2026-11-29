# Nearby cycles with an algebraically closed generic field

This module compares the nearby cycles of a strict chart formed with two choices of geometric
generic field: the separable generic closure `Ω_s` and its algebraic closure `Ω_a`. Both have
the same total space, special fibre and source. Its row in §4.4 of
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md` is `NearbyGenericFibre`, with the
statement `NearbyGenericFibreComparisonStatement`. The name is that of the design note. The module
adds the definitions `algebraicGenericClosure`, `genericClosureInclusion`,
`algebraicNearbyGeneric`, `algebraicTraitNearbyModel`, `algebraicGenericFibreMap`,
`algebraicGenericFibreHom`, `algebraicNearbyGenericGalois`, `algebraicTraitNearbyModelGalois`,
`nearbyGenericFibreComparison`, `algebraicChartSpecialization` and
`algebraicNearbyCyclesAction`, which the statement needs. It also adds the lemmas
`algebraMap_unramified_algebraicGenericClosure`, `genericClosureInclusion_comp`,
`algebraicGenericFibreMap_fst` and `lift_algebraMap_unramified`, which the definitions use.

## Notation

`K' = endField k` is the fraction field of the end trait. `Ω_s = endGenericClosure k` is the
separable closure of `K'` in `SeparableClosure (LaurentSeries k)`. `K^nr = endUnramifiedField k`
is the maximal unramified subextension of `Ω_s`, and `S^nr = Spec R^nr` with
`R^nr = endStrictRing k` is the strict target trait. These are the objects of the modules
`Langlands.Correspondence.Laumon.Traits` and `Langlands.Correspondence.Laumon.StrictTargetTrait`.

For a chart `f : X ⟶ Spec A` with base map `ι : A →+* R^nr`, the strict chart `X^nr`, its special
fibre `X^nr_s̄ = strictChartSpecial ι f` and its generic fibre `X^nr ×_{S^nr} Spec K^nr` are
those of the module `Langlands.Correspondence.Laumon.NearbyCycles`. So is the model
`M_s = traitNearbyModel ι f`. Its geometric generic fibre is
`traitNearbyGeneric ι f = (X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_s`, and `j = ε` is the
projection to `X^nr`. Its nearby cycles are `Ψ_s = Li^* Rj_* Lε^*`, with coefficients in a
commutative condensed ring `Λ`.

## Definitions

- `algebraicGenericClosure k` is `Ω_a = AlgebraicClosure Ω_s`. The module gives its field
  structure and the inclusions `Ω_s ⟶ Ω_a` and `K^nr ⟶ Ω_a` explicitly, by the Mathlib
  instances `AlgebraicClosure.instField` and `AlgebraicClosure.instAlgebra`. The lemma
  `algebraMap_unramified_algebraicGenericClosure` says that `K^nr ⟶ Ω_a` is the composite
  `K^nr ⟶ Ω_s ⟶ Ω_a`. Since `Ω_s` is separably closed, `Ω_a` is purely inseparable over `Ω_s`
  (Mathlib, `Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed`). So `Ω_s` is the subfield
  of `Ω_a` of the elements separable over `K^nr`, as in the design note.
- `genericClosureInclusion k` is `Spec Ω_a ⟶ Spec Ω_s`.
- `algebraicNearbyGeneric ι f` is `(X^nr ×_{S^nr} Spec K^nr) ×_{K^nr} Spec Ω_a`.
- `algebraicTraitNearbyModel ι f` is the model `M_a` with this geometric generic fibre. It is
  the weil-conjectures Galois layer `NearbyCyclesModel.galoisLayer` of `strictChartModel ι f`
  along `strictChartGenericPoint ι f` and `K^nr ⟶ Ω_a`, exactly as `traitNearbyModel ι f` is
  for `K^nr ⟶ Ω_s`. Its total space, special fibre, `i` and source are those of `M_s`. Its
  `j` and `ε` are the projection to `X^nr`. Write `Ψ_a` for its nearby cycles.
- `algebraicGenericFibreMap ι f : algebraicNearbyGeneric ι f ⟶ traitNearbyGeneric ι f` is the
  base change `g` of `Spec Ω_a ⟶ Spec Ω_s`. It is the identity on the first factor
  (`algebraicGenericFibreMap_fst`).
- `algebraicGenericFibreHom ι f : M_a ⟶ M_s` is the morphism of models over the identities of
  `X^nr` and of `X^nr_s̄`. It is the identity on total spaces and `g` on geometric generic
  fibres, so `j_a = g ≫ j_s` and `ε_a = g ≫ ε_s`.
- For `σ ∈ Gal(Ω_s/K')` with `(strictRingGalois σ).comp ι = ι` and a ring map
  `τ : Ω_a →+* Ω_a` lifting `σ` (`hτ`), `algebraicNearbyGenericGalois f σ hσ τ hτ` is the
  automorphism of the geometric generic fibre over `Ω_a`. It is the fibre product of
  `strictChartGenericGalois f σ hσ` with `Spec τ` over `Spec (unramifiedGalois σ)`. The lemma
  `lift_algebraMap_unramified` says that `τ` restricts on `K^nr` to `unramifiedGalois σ`.
  `algebraicTraitNearbyModelGalois f σ hσ τ hτ` is the automorphism of `M_a` over
  `strictChartGalois f σ hσ` and `strictChartSpecialGalois f σ hσ`. It is the analogue of the
  Library automorphism `traitNearbyModelGalois f σ hσ` of `M_s`.
- `nearbyGenericFibreComparison Λ ι f K : Ψ_s K ⟶ Ψ_a K`, for a complex `K` on `X^nr`, is the
  generic-fibre comparison. It is the weil-conjectures pullback exchange
  `NearbyCyclesModel.Hom.pullbackExchange` of `algebraicGenericFibreHom ι f`, of type
  `L(𝟙)^* Ψ_s ⟶ Ψ_a L(𝟙)^*`, composed with the identifications `L(𝟙)^* ≅ 𝟭`
  (`leftDerivedUpperStarId`) on the special fibre and on `X^nr`.
- `algebraicChartSpecialization Λ f K : Li^* K ⟶ Ψ_a K` is specialization on `M_a`. It is
  defined as the Library `chartSpecialization` is on `M_s`: the weil-conjectures
  `NearbyCyclesModel.twistSpecializationMap` for the identification `Lε_a^* K ≅ Lj_a^* K` given
  by `ε_a = j_a ≫ 𝟙`.
- `algebraicNearbyCyclesAction Λ f B σ hσ τ hτ` is the action of `(σ, τ)` on `Ψ_a(B^nr)`, for a
  complex `B` on `X` with pullback `B^nr = strictChartPullback Λ ι f B`. It is defined as the
  Library `nearbyCyclesAction` is on `Ψ_s(B^nr)`. It is the pullback exchange of
  `algebraicTraitNearbyModelGalois f σ hσ τ hτ` at `B^nr`, followed by `Ψ_a` of the
  identification of the pullback of `B^nr` along `strictChartGalois f σ hσ` with `B^nr`.

## Statement

`NearbyGenericFibreComparisonStatement` has five parts.

1. Unique lifts. Every `σ ∈ Gal(Ω_s/K')` has exactly one lift to a ring map `τ : Ω_a →+* Ω_a`
   with `τ ∘ (Ω_s ⟶ Ω_a) = (Ω_s ⟶ Ω_a) ∘ σ`. So the action on `Ψ_a` in part 3 is the lifted
   Galois action. The lift exists because `Ω_a` is algebraically closed and algebraic over
   `Ω_s` (Mathlib, `IsAlgClosed.lift`). It is unique because `Ω_a` is purely inseparable over
   `Ω_s` (Mathlib, `IsPurelyInseparable.injective_comp_algebraMap`).
2. Invertibility. For every chart, every `Λ` and every complex `K` on `X^nr`, the comparison
   `nearbyGenericFibreComparison Λ ι f K : Ψ_s K ⟶ Ψ_a K` is an isomorphism.
3. Galois actions. For `σ` preserving `ι`, every lift `τ` and every complex `B` on `X`, the
   comparison at `B^nr` intertwines the actions. The pullback of the comparison along
   `strictChartSpecialGalois f σ hσ`, followed by `algebraicNearbyCyclesAction`, equals
   `nearbyCyclesAction Λ f B σ hσ` followed by the comparison.
4. Specialization. For every complex `K` on `X^nr`, `chartSpecialization Λ f K` followed by the
   comparison is `algebraicChartSpecialization Λ f K`. This is specialization for an arbitrary
   input.
5. Coefficients. For every map `a : Λ ⟶ Λ'` of commutative condensed rings and every `K` on
   `X^nr`, the comparison commutes with the coefficient comparisons of the two models. The image
   of the comparison under `T_a = L(Mod.extendScalars (coefficientMap a _))`, followed by the
   weil-conjectures `NearbyCyclesModel.extendScalarsComparison` of `M_a` at `K`, equals the
   Library `chartNearbyCyclesCoefficientMap f a K` of `M_s` followed by the comparison at
   `T_a K`. Let `L` be a finite subextension of `E = ℚ̄_ℓ` over `ℚ_ℓ`, with integers `𝒪_L`,
   uniformizer `π_L` and residue field `𝔽_L = 𝒪_L ⧸ (π_L)`. The reduction tower is the case of
   the condensed reductions `𝒪_L ⟶ 𝒪_L ⧸ (ℓⁿ)`
   (`Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n`) and `𝒪_L ⟶ 𝔽_L`
   (`Profinite.padicIntegersRingObjToResidueField ℓ L.1`). Rationalization is the case of each map
   in `𝒪_L ⟶ L ⟶ E` (`padicIntegersRingObjToContinuousMapRingObj ℓ L` and
   `Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L`). These are the reductions of the same finite
   coefficient lattice `𝒪_L` that is rationalized.

## Sources

In SGA 7 XIII, 1.3.1–1.3.3, pp. 94–95, the nearby-cycle functor `Ψ` of a scheme over a
henselian trait is formed with the geometric generic point given by a separable closure of the
generic field. In 1.2.4.2, p. 91, the oriented topos used there is constructed independently of
the choice of separable closure, up to unique isomorphism. The generic sheaf is treated as a
functor of the choice of separable closure. The derived nearby cycles of SGA 7 XIII, 2.1.1,
pp. 98–99, are formed in the same way, for bounded below étale complexes with torsion prime to
the residue characteristic. So is their specialization triangle (1.4.2.2), pp. 97–98. The
strict-local formula is (2.1.2.3), p. 99. SGA 4½, *Th. finitude*, 3.1 and Théorème 3.2, p. 244,
also use a separable closure for the constructibility of nearby cycles over a strictly local
trait. Proposition 3.7, p. 247, compares nearby cycles over a surjective morphism of strictly
local traits with compatible generic geometric points. It applies to étale sheaves with torsion
prime to the residue characteristic. Laumon (2.4.2)–(2.4.2.3), pp. 162–163, forms the local
Fourier transforms from these vanishing cycles, following SGA 7 XIII (2.1.1).

The comparison with an algebraically closed generic field is internal to the formalization. In
the design note, the continuity argument applies a strict-trait comparison along
`R^nr ⟶ k̄[[t']]` with algebraically closed generic fields, while the strict charts use `Ω_s`.
The statement makes the passage between the two explicit. The comparison across `Ω_a/Ω_s` is
the topological invariance of the étale site under the universal homeomorphism
`Spec Ω_a ⟶ Spec Ω_s`, in the form of the weil-conjectures exchange theorem below. It is not the
argument of SGA 7 XIII 1.2.4.2, which concerns the choice of a separable closure.

## The weil-conjectures theorems the statement specializes

- Part 2 specializes
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isUniversalHomeomorphism_generic`
  (`SixFunctors.NearbyCycles.UniversalHomeomorphismExchange`) to `N = M_s` and `g`. Its
  hypotheses are the following. The source model has the total space and the special fibre `i`
  of `N`, generic fibre `G`, `j = g ≫ j_N` and `ε = e` with `g ≫ ε_N = e`. The morphism of models
  lies over the identities of the source and of the special fibre. It is the identity on total
  spaces and `g` on generic fibres, and `g` is a universal homeomorphism. `M_a` and
  `algebraicGenericFibreHom` have this form, with `e = g ≫ ε_s`. `Spec Ω_a ⟶ Spec Ω_s` is one by
  `Algebra.IsUniversalHomeomorphism.of_isPurelyInseparable`
  (`AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Algebra`), and universal homeomorphisms
  are stable under base change. The identifications `L(𝟙)^* ≅ 𝟭` are isomorphisms.
- Part 4 uses the description of this exchange as `Li^* Rj_{s,*}` of the unit of
  `Lg^* ⊣ Rg_*`, `NearbyCyclesModel.Hom.pullbackExchange_app_of_total_eq_id`
  (`SixFunctors.NearbyCycles.ExchangeGenericUnit`). The unit of `Lj_a^* ⊣ Rj_{a,*}` for
  `j_a = g ≫ j_s` is the composite of the units for `j_s` and for `g`, as in the design note.
- Part 3 is the square law `NearbyCyclesModel.Hom.pullbackExchange_square`
  (`SixFunctors.NearbyCycles.ExchangeCoherence`). It holds for any commutative square of
  morphisms of models, with commuting total-space maps, generic maps and base maps on the
  sources and special fibres. It applies to the square
  `algebraicTraitNearbyModelGalois ≫ algebraicGenericFibreHom =
  algebraicGenericFibreHom ≫ traitNearbyModelGalois` of morphisms of models. Its total-space
  maps are both `strictChartGalois f σ hσ`, and its generic maps agree because `τ` lifts `σ`. It
  is then combined with the naturality of the comparison in `K`.
- Part 5 is the coefficient-change square
  `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`
  (`SixFunctors.NearbyCycles.KunnethCoefficientChange`) for `algebraicGenericFibreHom`. It holds
  for every morphism of models and every map of commutative condensed rings. It is
  combined with the compatibility of `derivedUpperStarExtendScalarsIso` with the identity
  pullbacks. `chartNearbyCyclesCoefficientMap f a K` is
  `NearbyCyclesModel.extendScalarsComparison` of `M_s` at `K`, written with `Functor.map_comp`
  expanded.

The statement is about the charts over the strict target trait `S^nr` of the Library. The
invertibility theorem of part 2 is not a statement about arbitrary morphisms of models with a
universal homeomorphism on generic fibres. It needs the identity maps on source, special fibre
and total space described above, and these hold for the comparison here.

## External declarations

At weil-conjectures commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for every definition, lemma and statement of this
module and for each external declaration named in this section, except `CategoryTheory.Mod`,
which depends on no axioms. The main operations and theorems are the following.

- In the namespace `AlgebraicGeometry.ProEtale.CondensedRing`, from `SixFunctors.NearbyCycles`:
  `NearbyCyclesModel`, `NearbyCyclesModel.Hom` and the nearby-cycle functor
  `NearbyCyclesModel.nearbyCycles` (`Basic`), `NearbyCyclesModel.galoisLayer`
  (`GaloisLayer`), `NearbyCyclesModel.Hom.pullbackExchange` (`Exchange`),
  `leftDerivedUpperStarCompOfEq` (`HomComp`) and `NearbyCyclesModel.extendScalarsComparison`
  (`KunnethCoefficientChange`). Also `NearbyCyclesModel.twistSpecializationMap`
  (`TraceFormula.Specialization.NearbyCyclesTateTwist`) and `leftDerivedUpperStarId`
  (`SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`).
- The theorems named in the previous section. In the same namespace these are
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isUniversalHomeomorphism_generic`,
  `NearbyCyclesModel.Hom.pullbackExchange_app_of_total_eq_id`,
  `NearbyCyclesModel.Hom.pullbackExchange_square` and
  `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`. Also in that namespace is
  `isIso_derivedUpperStarLowerStarAdjunction_unit_of_isUniversalHomeomorphism`
  (`SixFunctors.NearbyCycles.CartesianModelUnit`), the topological invariance of the unit, on
  which the first of them rests. The last one is the instance
  `Algebra.IsUniversalHomeomorphism.of_isPurelyInseparable`
  (`AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Algebra`).
- The derived pullback written `L((g)^*⟦Λ⟧)` is the total left derived functor
  `CategoryTheory.Functor.leftDerivedFunctor`
  (`CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`, scoped notation `L(F)`) of the
  pullback of module objects `AlgebraicGeometry.ProEtale.CondensedRing.upperStar`
  (`SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`, scoped notation `(g)^*⟦Λ⟧`). The
  nearby-cycle functor of a model, `L((ε)^*⟦Λ⟧) ⋙ R((j)_*⟦Λ⟧) ⋙ L((i)^*⟦Λ⟧)`, also involves
  the direct image `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` (same module, scoped
  notation `(g)_*⟦Λ⟧`) and `CategoryTheory.Functor.rightDerivedFunctor`
  (`CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs`, scoped notation `R(F)`).
- The derived categories are those of the local instance
  `HasDerivedCategory.ofIsGrothendieckAbelian`
  (`CategoryTheory.GrothendieckAbelian.HasDerivedCategory`), installed with priority 20000 by the
  `attribute [local instance 20000]` line. The `attribute [-instance]` line removes the monoidal
  instances `CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`
  (`CategoryTheory.ProEtaleCoefficients.RegularScalarExtensionMultiplication`) from instance
  search in this file, as in the Library module `Langlands.Correspondence.Laumon.NearbyCycles`.
- The coefficient changes `AlgebraicGeometry.ProEtale.coefficientMap`
  (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients`),
  `CategoryTheory.Mod.extendScalars` (`CategoryTheory.ModuleObjects.ExtendScalars`) and
  `AlgebraicGeometry.ProEtale.condensedRingObj` (`SixFunctors.ProEtale.ModuleObject.Basic`).
- From Mathlib: `AlgebraicClosure`, `AlgebraicClosure.instField`,
  `AlgebraicClosure.instAlgebra`, `IsAlgClosed.lift`,
  `IsPurelyInseparable.injective_comp_algebraMap` and
  `Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed`. The coefficient categories are built
  from Mathlib's `AlgebraicGeometry.Scheme.ProEt.topology` and `CategoryTheory.Mod`.

The following list gives every weil-conjectures constant that occurs in the elaborated types and
values of the declarations of this module, by the weil-conjectures module (under
`WeilConjectures`) that declares it. Besides the operations above, these are the instances that
instance search selects (sheaf and module-object categories, their monoidal, abelian and
Grothendieck abelian structures, sheafification and resolutions) and auxiliary proof terms
`_proof_n`. Each of them reports `[propext, Classical.choice, Quot.sound]`.

- `Algebra.Homology.RingedCoefficientProjection.RingedCoefficientProjectionDataSupplement`: in
  `SheafOfModules.RingedCoefficientProjection`, `cachedSheafifyModules` and
  `cachedWeakSheafifyModules`.
- `AlgebraicGeometry.CondensedClosedSupportAdjunction`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `supportModules` with `_proof_1` and `_proof_2` and
  `supportModules_grothendieck`.
- `AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `cachedExactSequential` (private),
  `cachedModulePreadditive` (private), `cachedTensorLeftSequential` (private) and
  `cachedTensorRightSequential` (private).
- `AlgebraicGeometry.InternalDerivedScalarComparisons`: in
  `AlgebraicGeometry.ProEtale.QuotientChange`, `Modules` with `_proof_1` and `_proof_2` and
  `extension`.
- `AlgebraicGeometry.InternalSectionTotalComparison`: in
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison`, `coefficientMonoid` with `_proof_1` and
  `_proof_2`.
- `AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`: in `AlgebraicGeometry.Scheme`,
  `proEtaleSiteSmall` (private).
- `AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`: in
  `AlgebraicGeometry.ProEtale.QuotientChange`, `module_tensor_four` (private), `module_tensor_left`
  (private) and `module_tensor_right` (private).
- `AlgebraicGeometry.SectionRepresentativeTensorArrow`: in
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison`, `compactInternalDerivedCategory`.
- `CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`: in `CategoryTheory.Functor`,
  `PreservesKFlatQuasiIso` and `leftDerivedFunctor`.
- `CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs`: in `CategoryTheory.Functor`,
  `rightDerivedFunctor`.
- `CategoryTheory.GrothendieckAbelian.HasDerivedCategory`: in `HasDerivedCategory`,
  `ofIsGrothendieckAbelian`.
- `CategoryTheory.GrothendieckAbelian.HasSheafify`: in `CategoryTheory.GrothendieckTopology`,
  `hasSheafify_proEtTopology`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.Defs`: in `AlgebraicGeometry.ProEtale`,
  `sheafBraidedCategory`, `sheafMonoidalCategory` and `sheafSymmetricCategory`; in
  `CategoryTheory.GrothendieckTopology`, `braidedCategory_sheaf_of_essentiallySmall` and
  `monoidalCategory_sheaf_of_essentiallySmall` with `_proof_1`.
- `CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits`: in `AlgebraicGeometry.ProEtale`,
  `preservesColimitsOfSize_tensorLeft_sheaf`, `preservesColimitsOfSize_tensorRight_sheaf`,
  `preservesFiniteColimits_tensorLeft_sheaf` and `sheafMonoidalClosed`.
- `CategoryTheory.GrothendieckAbelian.Sheaf`: in `CategoryTheory.GrothendieckTopology`,
  `isGrothendieckAbelian_sheaf_proEtTopology`.
- `CategoryTheory.ModuleObjects.ExtendScalars`: in `CategoryTheory.Mod`, `extendScalars`.
- `CategoryTheory.ModuleObjects.GrothendieckAbelian`: in `CategoryTheory.Mod`,
  `instIsGrothendieckAbelian_weilConjectures`.
- `CategoryTheory.ModuleObjects.Monoidal`: in `CategoryTheory.Mod`, `monoidalCategory`.
- `CategoryTheory.Monoidal.Mod.Abelian`: in `CategoryTheory.Mod`, `instAbelian` and
  `instPreadditive`.
- `CategoryTheory.Monoidal.Mod.Limits`: in `CategoryTheory.Mod`,
  `instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`.
- `CategoryTheory.RingObjects.Ab`: in `AddCommGrpCat`, `monoidalCategory`, `monoidalClosed`,
  `monoidalPreadditive` and `symmetricCategory`.
- `FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives`: in
  `CategoryTheory.Abelian`, `HasKInjectiveResolutions`.
- `FromJoel.CategoryTheory.Abelian.Flat.Basic`: in `CategoryTheory.Abelian`,
  `HasFunctorialFlatResolution`.
- `Mathlib.CategoryTheory.Sites.Monoidal`: in `CategoryTheory.Sheaf`, `monoidalPreadditive`.
- `SixFunctors.NearbyCycles.Basic`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `NearbyCyclesModel`, `NearbyCyclesModel.Hom`, `NearbyCyclesModel.Hom.mk`,
  `NearbyCyclesModel.generic`, `NearbyCyclesModel.i`, `NearbyCyclesModel.j`,
  `NearbyCyclesModel.nearbyCycles` with `_proof_1` and `_proof_2`, `NearbyCyclesModel.total` and
  `NearbyCyclesModel.ε`.
- `SixFunctors.NearbyCycles.Exchange`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `NearbyCyclesModel.Hom.pullbackExchange`.
- `SixFunctors.NearbyCycles.GaloisLayer`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `NearbyCyclesModel.galoisLayer`.
- `SixFunctors.NearbyCycles.HomComp`: in `AlgebraicGeometry.ProEtale.CondensedRing`,
  `leftDerivedUpperStarCompOfEq`.
- `SixFunctors.NearbyCycles.KunnethCoefficientChange`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `NearbyCyclesModel.extendScalarsComparison`.
- `SixFunctors.ProEtale.ModuleObject.Basic`: in `AlgebraicGeometry.ProEtale`, `condensedRingObj`,
  `isCommMonObj_condensedRingObj`, `laxBraided_upperStarFromPoint`, `upperStarFromPoint` and
  `pointLowerStar._proof_1`.
- `SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients`: in `AlgebraicGeometry.ProEtale`,
  `coefficientMap` with `_proof_1`.
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `modulesFlat` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`: in the root
  namespace, `essentiallySmallSelfInstance` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange`: in the root namespace,
  `finiteProperCache11` and `finiteProperCache9`.
- `SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `preservesKFlatQuasiIso_upperStar` and
  `cachedCoequalizers` (private).
- `SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `leftDerivedUpperStarId`.
- `SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `lowerStar`, `upperStar` and `upperStar_additive`.
- `TraceFormula.Specialization.NearbyCyclesTateTwist`: in
  `AlgebraicGeometry.ProEtale.CondensedRing`, `NearbyCyclesModel.twistSpecializationMap`.

The Library declarations used are `strictChart`, `strictChartSpecial`, `strictChartModel`,
`strictChartGenericPoint`, `traitNearbyGeneric`, `traitNearbyModel`, `strictChartGalois`,
`strictChartGenericGalois`, `strictChartSpecialGalois`, `strictChartGenericGalois_fst`,
`strictChartSpecialGalois_fst`, `strictChartGalois_projection`, `strictChartPullback` and
`nearbyCyclesAction` (`Langlands.Correspondence.Laumon.NearbyCycles`). Also `chartSpecialization`
and `chartNearbyCyclesCoefficientMap` (`Langlands.Correspondence.Laumon.NearbySpecialization`),
`unramifiedGalois` and `strictRingGalois` (`Langlands.Correspondence.Laumon.StrictTargetTrait`),
and `endGenericClosure`, `endUnramifiedField`, `endField` and `endStrictRing`
(`Langlands.Correspondence.Laumon.Traits`).
