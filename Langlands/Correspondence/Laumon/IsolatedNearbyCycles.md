# Isolated points of the support of nearby cycles

The module states Laumon (1987), Lemme (2.5.3.2), printed p. 167, on the
strict charts of `NearbyCycles`, with `ℚ̄_ℓ` coefficients. It also states the
two steps of Laumon's proof as separate claims. One of them is the proper exchange
of SGA 7 XIII, (2.1.7.1), printed p. 101. The proposition is
`IsolatedNearbyCyclesSummandStatement`, the statement of the row
`IsolatedNearbyCycles`. The other declarations of the module construct the maps
of strict charts, of their fibres and of their nearby-cycles models that appear in
it. The module states the lemma and does not prove it.

## Laumon's lemma

Laumon's setting is a strictly henselian trait `(S, s, η)` and a commutative
triangle `h : X → Y` over `S` of separated morphisms of finite type, with structure
maps `f : X → S` and `g : Y → S`. Let `x` be a closed point of `X` with image `y` in
`Y`, and `K ∈ D^b_c(X_η, ℚ̄_ℓ)`. Suppose `h` is compactifiable and `h_η : X_η → Y_η`
is proper. Suppose also that `x` is an isolated point of the intersection of the
support of `RΨ_f(K)` with the fibre `h_s^{-1}(y) = X_y`. Then for every geometric
point `x̄` at `x`, with image `ȳ` in `Y`, the stalk `RΨ_f(K)_x̄` is a direct
summand of `RΨ_g(Rh_{η*} K)_ȳ` in `D^b_c(ℚ̄_ℓ)`.

Laumon's proof first reduces to the case where `h` is proper. Then
`RΨ_g(Rh_{η*} K) = Rh_{s*} RΨ_f(K)` by SGA 7 XIII (2.1.7.1). By proper base change
the stalk at `ȳ` is `RΓ(X_ȳ, RΨ_f(K))`. The isolation hypothesis makes `RΨ_f(K)_x̄`
a direct summand of this complex.

The module carries out the reduction to proper `h` explicitly. A compactification
`X ⟶[j] Z ⟶[ḡ] Y` of `h` is a `Compactification h` of weil-conjectures: `j` is an
open immersion, `ḡ` is proper and `h = j ≫ ḡ`. Laumon's proper case is then applied to
`ḡ` and the zero extension `j_! K`. Since `h_η` is proper and `ḡ_η` is separated, the
open immersion `j_η` is proper. Its image is therefore open and closed, so `j_{η!} K` and
`Rj_{η*} K` agree, and `Rḡ_{η*} j_{η!} K` is `Rh_{η*} K`.

## Charts and their maps

As in `NearbyCycles`, `S^nr = Spec (endStrictRing k)` is the strict trait over the
field `k` (finite in the statement), `ι : A →+* endStrictRing k` is a ring map, and the strict chart
of `f : X ⟶ Spec A` is `strictChart ι f = X ×_{Spec A} S^nr`. Its nearby-cycles model
`traitNearbyModel ι f` has the geometric generic fibre `traitNearbyGeneric ι f` over
`Ω_s` and the special fibre `strictChartSpecial ι f`. A complex `K` on the whole chart
`X^nr` has nearby cycles `Ψ_X(K)` on the special fibre. These depend only on the
restriction of `K` to the geometric generic fibre, which plays the role of Laumon's
complex on `X_η`.

For a morphism `u : X₁ ⟶ X₂` with `u ≫ f₂ = f₁` over `Spec A`:

- `strictChartMap ι u hu : X₁^nr ⟶ X₂^nr` is `u × 𝟙`. It commutes with the
  structure maps to `S^nr` (`strictChartMap_structure`) and with the projections to
  `X₁` and `X₂` (`strictChartMap_projection`).
- `isPullback_strictChartMap` proves that the square formed by `strictChartMap ι u hu`,
  `u` and the two chart projections is Cartesian. So `strictChartMap ι u hu` is an open
  immersion when `u` is (`isOpenImmersion_strictChartMap`).
- `strictChartGenericMap` and `strictChartSpecialMap` are the induced maps of the
  generic fibres over `K^nr` and of the special fibres.
  `strictChartGenericMap_point` records the compatibility with the generic points.
- `traitNearbyGenericMap` is the induced map of the geometric generic fibres, and
  `traitNearbyGenericMap_comm` proves its compatibility with the maps `j`.
- `traitNearbyModelMap` assembles these maps into a morphism of nearby-cycles models,
  a `NearbyCyclesModel.Hom` of weil-conjectures. Its total map is `strictChartMap`, its
  special map is `strictChartSpecialMap` and its generic map is `traitNearbyGenericMap`.

The morphism of models has the weil-conjectures exchanges
`NearbyCyclesModel.Hom.pushforwardExchange`, `Ψ_Y ∘ Ru_* ⟶ Ru_{s*} ∘ Ψ_X`, of
SGA 7 XIII (2.1.7.1), and `NearbyCyclesModel.Hom.pullbackExchange`,
`Lu_s^* ∘ Ψ_Y ⟶ Ψ_X ∘ Lu^*`, of SGA 7 XIII (2.1.7.2), printed p. 101.

## The compactified charts

Fix `g : Y ⟶ Spec A`, `h : X ⟶ Y` and a compactification `c` of `h`, with
`c.i = j` and `c.g = ḡ`. The charts are those of `h ≫ g` (for `X`), `c.g ≫ g`
(for `Z`) and `g` (for `Y`). `compactification_i_structure` proves that `j` is a map
over `Spec A`.

- `compactificationChartOpen` is the open immersion `j^nr : X^nr ⟶ Z^nr`, and
  `compactificationChartProper` is `ḡ^nr : Z^nr ⟶ Y^nr`.
  `strictChartSpecialMap_compactification` proves that the special-fibre maps of
  `j` and `ḡ` compose to that of `h`.
- `compactifiedZeroExtension` is the zero extension
  `j^nr_! K = D((j^nr)_!open⟦Λ⟧).obj K` along the open immersion. The extension by
  zero `openImmersionLowerShriek` is exact, and `D(F)` (Mathlib's
  `Functor.mapDerivedCategory`) applies an exact functor to derived categories.
- `compactifiedZeroExtensionToDirectImage` is the canonical map
  `j^nr_! K ⟶ Rj^nr_* K`. The unit `K ⟶ L(j^nr)^* j^nr_! K` of the
  weil-conjectures adjunction `derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction'`
  is an isomorphism (`isIso_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit`).
  The map is the adjoint of its inverse under `derivedUpperStarLowerStarAdjunction`.
- `compactifiedNearbyComparison` is
  `Ψ_Y(Rḡ^nr_* j^nr_! K) ⟶ Ψ_Y(R(j^nr ≫ ḡ^nr)_* K)`. It is `Ψ_Y` of the direct image of
  the canonical map, followed by the composition isomorphism `rightDerivedLowerStarComp`.
  Here `j^nr ≫ ḡ^nr` is the chart map of `h = j ≫ ḡ`.
- `compactifiedProperExchange` is the proper exchange
  `Ψ_Y(Rḡ^nr_* j^nr_! K) ⟶ Rḡ_{s*} Ψ_Z(j^nr_! K)` of `traitNearbyModelMap` for `ḡ`.

For a geometric point `x : Spec F ⟶ X_s`, with `ȳ = x ≫ h_s`,
`isolatedNearbyStalkRestriction` is the restriction from the target nearby stalk at
`ȳ` to the source nearby stalk at `x`:

```
Lȳ^* Ψ_Y(Rḡ^nr_* j^nr_! K) ⟶ Lȳ^* Rḡ_{s*} Ψ_Z(j^nr_! K) ≅ L(x ≫ j_s)^* Lḡ_s^* Rḡ_{s*} Ψ_Z(j^nr_! K)
  ⟶ L(x ≫ j_s)^* Ψ_Z(j^nr_! K) ≅ Lx^* Lj_s^* Ψ_Z(j^nr_! K) ⟶ Lx^* Ψ_X(L(j^nr)^* j^nr_! K) ≅ Lx^* Ψ_X(K).
```

The arrows are, in order: the proper exchange; `leftDerivedUpperStarCompOfEq`, which
uses `x ≫ j_s ≫ ḡ_s = ȳ`; the counit of `Lḡ_s^* ⊣ Rḡ_{s*}`;
`leftDerivedUpperStarComp`; the pullback exchange of the open immersion of models; and
`Ψ_X` of the inverse of the unit. After proper base change, the third arrow is the
restriction from `RΓ(Z_ȳ, Ψ_Z(j_! K))` to the stalk at the point of `Z_ȳ` given by
`x`. Nearby cycles commute with étale localization (SGA 7 XIII (2.1.7.2)), so the
fifth arrow is an isomorphism, which identifies `Ψ_Z(j_! K)` on `X_s` with `Ψ_X(K)`.

## The statement

`IsolatedNearbyCyclesSummandStatement` takes a prime `ℓ`, a finite field `k` with
`ringChar k ≠ ℓ` and the coefficient ring `Λ = Profinite.padicAlgClRingObj ℓ` of
`ℚ̄_ℓ`. The data are a ring map `ι : A →+* endStrictRing k`, schemes `X` and `Y`,
`g : Y ⟶ Spec A` and `h : X ⟶ Y`. The strict charts of `g` and of `h ≫ g` are
locally of finite type, quasi-compact and separated over `S^nr`, and
`strictChartGenericMap h` (the map `h_η`) is proper. Then for every
compactification `c` of `h` and every bounded constructible `K` on `X^nr`
(`boundedConstructible`) the following three claims hold.

1. `compactifiedProperExchange` is an isomorphism. This is the proper exchange of
   SGA 7 XIII (2.1.7.1) for the proper map `ḡ^nr` and the bounded constructible complex
   `j^nr_! K`. The weil-conjectures theorem
   `NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper`, in
   `WeilConjectures.TraceFormula.Specialization.NearbyProperExchange`, proves this
   exchange for models of finite type over `Spec k'⟦t⟧` (`NearbyCyclesModel.IsTraitModel`).
   The strict charts here are models over `S^nr`, and the module states the exchange for
   them.
2. `compactifiedNearbyComparison` is an isomorphism. This is the identification
   `Ψ_Y(Rḡ_* j_! K) = Ψ_Y(Rh_* K)` of the reduction step. It uses the properness of `h_η`.
   Nearby cycles on `Y^nr` depend only on the restriction to the geometric generic fibre.
   There the direct image commutes with restriction, and the canonical map
   `j_! K ⟶ Rj_* K` is an isomorphism because the generic open immersion is also closed.
   Laumon's `Rh_{η*} K` is the generic restriction of `Rh_* K`, so this claim matches
   the target of the summand in his lemma with the target of claim 3.
3. Let `F` be a separably closed field and `x : Spec F ⟶ X_s` a geometric point whose
   image point is closed in `X_s`. Suppose there is an open `U` of `X_s` containing that
   point with the following property. For every separably closed field `Ω` and every
   geometric point `w : Spec Ω ⟶ X_s` whose image point lies in `U`, has the same image
   in `Y_s` under `h_s` and differs from the image point of `x`, the stalk
   `Lw^* Ψ_X(K)` is zero. Then `isolatedNearbyStalkRestriction` is a split
   epimorphism.

The hypothesis of claim 3 says that the image point of `x` is isolated in the
intersection of the support of `Ψ_X(K)` with the fibre of `h_s` through it, the
support being read on geometric stalks. Laumon's `x` is a closed point of `X` lying
in the special fibre, where `RΨ_f(K)` lives. A point of `X_s` is closed in `X_s` if and
only if it is closed in `X^nr`, since the special fibre is closed. Laumon's
conclusion that `Ψ_X(K)_x̄` is a direct summand of the target stalk becomes a split
epimorphism onto `Ψ_X(K)_x̄`. Its section is the inclusion of the summand.

Claim 3 follows Laumon's proof. By claim 1 and proper base change on the special
fibres, the target stalk is `RΓ(Z_ȳ, Ψ_Z(j_! K))`, where `Z_ȳ` is the fibre of `ḡ_s`
over `ȳ`. The residue field of `S^nr` is an algebraic closure of the finite field `k`, and
`X_s`, `Y_s` and `Z_s` are of finite type over it. So the image point of `x`, which is
closed, and its image `y` in `Y_s`, which is closed too, both have this field as residue
field. The point of `Z_ȳ` given by `x` is then the only point of `Z_ȳ` over the image
point of `x`, and it is closed, being rational over `F`. The open `U` of `X_s` is also
open in `Z_s`. On `U`, the support of `Ψ_Z(j_! K) = Ψ_X(K)` meets the fibre only in
`x`. The Mayer–Vietoris sequence for the cover of `Z_ȳ` by the preimage of `U` and the
complement of `x` splits `RΓ(Z_ȳ, ·)` as the stalk at `x` plus the cohomology of the
complement. The restriction to the stalk is the projection onto the first summand.

Claim 3 does not use the properness of `h_η`. It is stated for the target
`Ψ_Y(Rḡ_* j_! K)`, on which the restriction map is defined. Claim 2 identifies this
target with Laumon's.

## Correspondence with the row

The row asks for the following, for a compactifiable map of finite-type trait models
that is proper on the generic fibre.

| Row item | Declaration |
| --- | --- |
| compactifiable map of finite-type trait models | `g`, `h`, `c : Compactification h` and the finite-type and separatedness hypotheses on the strict charts |
| proper on the generic fibre | `IsProper (strictChartGenericMap ι h rfl)` |
| proper exchange with the zero-extended complex computes the target nearby cycles by the special fibre | claims 1 and 2: `compactifiedProperExchange` and `compactifiedNearbyComparison` are isomorphisms |
| the contribution of an isolated closed support point is a direct summand | claim 3: `isolatedNearbyStalkRestriction` is a split epimorphism |

The chart, fibre and model maps, the zero extension and the canonical map
`j_! K ⟶ Rj_* K` are the auxiliary definitions that the row needs and that the
Library does not otherwise contain for these charts.

## External declarations

The module uses the ring `endStrictRing` of the Library module `Traits` and the
following declarations of the Library module `NearbyCycles`: `strictChart`,
`strictChartStructure`, `strictChartProjection`, `strictChartGeneric`,
`strictChartGenericPoint`, `strictChartSpecial`, `traitNearbyGeneric` and
`traitNearbyModel`.

The following weil-conjectures declarations are used directly in this module. Each
reports exactly `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
So do `IsolatedNearbyCyclesSummandStatement`, `isPullback_strictChartMap`,
`isOpenImmersion_strictChartMap` and `isolatedNearbyStalkRestriction`.

- Geometry: `AlgebraicGeometry.Compactification` and its fields
  `AlgebraicGeometry.Compactification.Z`, `AlgebraicGeometry.Compactification.g`,
  `AlgebraicGeometry.Compactification.i`, `AlgebraicGeometry.Compactification.comm` and
  `AlgebraicGeometry.Compactification.isOpenImmersion`; the structure morphism
  `CategoryTheory.Limits.pullback.toBase` of a pullback, which `simp` uses in the proof of
  `strictChartSpecialMap_compactification`; and the instances
  `AlgebraicGeometry.Scheme.isStrictlyHenselianLocalRing_of_isSepClosed` and
  `IsStrictlyHenselianLocalRing.toHenselianLocalRing`. Elaboration of the statement uses
  the last two in its auxiliary proof `IsolatedNearbyCyclesSummandStatement._proof_22`,
  through which a separably closed field is a strictly henselian, hence local, ring.
- Nearby cycles: `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.mk`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.pullbackExchange`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.pushforwardExchange`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.generic`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.total`,
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.j` and
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles`.
- Derived functors and adjunctions:
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` (the notation `(f)^*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar`,
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` (the notation `(f)_*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek` (the notation
  `(j)_!open⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteLimits_openImmersionLowerShriek`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteColimits_openImmersionLowerShriek`,
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction`,
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction'`,
  `AlgebraicGeometry.ProEtale.CondensedRing.isIso_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp`,
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq`,
  `AlgebraicGeometry.ProEtale.CondensedRing.rightDerivedLowerStarComp`,
  `CategoryTheory.Functor.leftDerivedFunctor` (the notation `L(F)`),
  `CategoryTheory.Functor.rightDerivedFunctor` (the notation `R(F)`),
  `CategoryTheory.Functor.PreservesKFlatQuasiIso`,
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`,
  `CategoryTheory.Abelian.HasKInjectiveResolutions`,
  `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian` and
  `HasDerivedCategory.ofIsGrothendieckAbelian`.
- Adic coefficients: `Profinite.padicAlgClRingObj`,
  `Profinite.padicAlgClCondensedRing`, `Profinite.isCommMonObj_padicAlgClRingObj`,
  `AlgebraicGeometry.ProEtale.condensedRingObj`,
  `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj` and
  `AlgebraicGeometry.ProEtale.boundedConstructible`.
- Instances found by elaboration for the monoidal, abelian and sheaf structures of
  the coefficient categories:
  `AddCommGrpCat.hasFunctorialFlatResolution`, `AddCommGrpCat.monoidalCategory`,
  `AddCommGrpCat.monoidalClosed`, `AddCommGrpCat.monoidalPreadditive`,
  `AddCommGrpCat.symmetricCategory`,
  `CategoryTheory.BraidedCategory.preservesColimitsOfShape_flip_curriedTensor_obj`,
  `CategoryTheory.Mod.braidedCategory`, `CategoryTheory.Mod.hasExactColimitsOfShape_int`,
  `CategoryTheory.Mod.hasFunctorialFlatResolution`, `CategoryTheory.Mod.instAbelian`,
  `CategoryTheory.Mod.instPreadditive`, `CategoryTheory.Mod.monoidalCategory`,
  `CategoryTheory.Mod.monoidalClosed`,
  `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures`,
  `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures`,
  `CategoryTheory.Mod.instPreservesFiniteColimitsTensorLeft_weilConjectures`,
  `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`,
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
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules`,
  `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules` and
  `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`.
- Private instances found by elaboration, grouped by defining module. Lean
  records each one under the name `_private.<module>.0.<name>`.
  - `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedModuleFlatResolution`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` and
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential`.
  - `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`:
    `AlgebraicGeometry.Scheme.proEtaleSiteSmall`.
  - `WeilConjectures.AlgebraicGeometry.ScalarPullbackSquareCoherence`:
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four`,
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` and
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right`.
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
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2` and
  `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`.
  The parents `Profinite.padicIntegersRingObj` and
  `AlgebraicGeometry.ProEtale.pointLowerStar` are not themselves used directly.

As in `NearbyCycles`, the module switches off the weil-conjectures instances
`CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`.
For that monoidal structure on abelian sheaves `Profinite.padicAlgClRingObj ℓ` is not
a ring object. As in `FourierRealization`, it also switches off
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, whose morphisms lie in
another universe. No term of the module uses these three instances. As in
`NearbyCycles`, the derived categories are those of the local instance
`HasDerivedCategory.ofIsGrothendieckAbelian`, installed with priority 20000 by the
`attribute [local instance 20000]` line.
