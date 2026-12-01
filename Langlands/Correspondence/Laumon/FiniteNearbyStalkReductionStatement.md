# Finite nearby stalks from the finiteness of nearby cycles of strict charts

The module `Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement` defines three
propositions about the nearby cycles `Ψ` of the strict charts of
`Langlands.Correspondence.Laumon.NearbyCycles`. It states them and does not prove them.

- `StrictChartNearbyConstructibleStatement` is Deligne's finiteness theorem for the nearby cycles
  of a strict chart at finite coefficient levels.
- `FiniteNearbyStalkActionStatement` is the first part of the Library statement
  `FiniteNearbyVanishingStalkActionStatement` of
  `Langlands.Correspondence.Laumon.NearbyCycleContinuity`, the part about `Ψ`.
- `FiniteNearbyStalkActionReductionStatement` says that the first implies the second.

## Notation

As in `Langlands.Correspondence.Laumon.NearbyCycleContinuity`: `k` is a finite field,
`K' = endField k`, `Ω_s = endGenericClosure k` its separable closure and
`G = Gal(Ω_s/K')` the arithmetic Galois group with its Krull topology. `R = endRing k` is the
ring of the end trait, `R^nr = endStrictRing k` its strict henselization, with fraction field
`K^nr = endUnramifiedField k` and residue field `k̄ = strictResidueRing k`, and
`I = Gal(Ω_s/K^nr)` is the inertia subgroup of `G`.

For a commutative ring `A`, a map `ι : A →+* R^nr` and a chart `f : X ⟶ Spec A`, the strict
chart is `X^nr = strictChart ι f`, with its structure map
`strictChartStructure ι f : X^nr ⟶ endStrictTrait k = Spec R^nr` and its special fibre
`strictChartSpecial ι f`. `Ψ` is the nearby-cycles functor of the model `traitNearbyModel ι f`.
Its source and total space are both `X^nr`, so `Ψ = Li^* Rj_* Lj^*`, where `j` is the map of the
geometric generic fibre over `Ω_s` to `X^nr` and `i` the inclusion of the special fibre.

The coefficients are a finite ring `T` with the discrete topology, through the condensed ring
`Profinite.continuousMapRingObj T` of continuous maps to `T`. A complex of sheaves of
`T`-modules on a scheme `Y` is an object of the derived category of module objects over
`condensedRingObj (Profinite.continuousMapRingObj T) Y` on the pro-étale site of `Y`, and
`boundedConstructible` is the condition of being bounded with constructible cohomology sheaves.

For a chart `f : X ⟶ Spec R` the map is `ι = endStrictRingHom k`. A rational point of the
special fibre is `x₀ : Spec k ⟶ X` with `x₀ ≫ f = Spec (endResidue k)`, and
`x = rationalStrictChartPoint x₀ hx₀ : Spec k̄ ⟶ strictChartSpecial ι f` is its lift.
`Hⁿ(Ψ(B)_x)` is `nearbyStalkCohomology … B x n`, the `n`-th cohomology of the coefficient
complex `arithmeticNearbyStalkComplex` of the stalk of `Ψ(B)` at `x`. `G` acts on it through
`rationalNearbyStalkAction` (module `Langlands.Correspondence.Laumon.NearbyCycles`).

## The propositions

- `StrictChartNearbyConstructibleStatement`: take a finite field `k`, a commutative ring `A`, a
  map `ι : A →+* R^nr`, a scheme `X` and a chart `f : X ⟶ Spec A` such that
  `strictChartStructure ι f` is locally of finite type and quasi-compact. Take also a finite
  discrete topological ring `T` in which the characteristic of `k` is a unit. Then
  `(traitNearbyModel ι f).PreservesBoundedConstructible (Profinite.continuousMapRingObj T)`
  holds. That is, for every bounded constructible complex `K` of sheaves of `T`-modules on
  `X^nr`, `Ψ(K)` is a bounded constructible complex on the special fibre.
- `FiniteNearbyStalkActionStatement`: take a finite field `k`, a chart
  `f : X ⟶ Spec R` that is locally of finite type and quasi-compact, a finite discrete
  topological ring `T` in which the characteristic of `k` is a unit, a bounded constructible
  complex `B` of sheaves of `T`-modules on `X`, a rational point `x₀` of the special fibre and
  an integer `n`. Then `Hⁿ(Ψ(B)_x)` is finite, and the family
  `σ ↦ Hⁿ(rationalNearbyStalkAction … B x₀ hx₀ σ)` indexed by `G` satisfies
  `IsDiscreteContinuousAction`: for all `v` and `w` the set of `σ` that send `v` to `w` is open
  in `G`. Its body is the first conjunct of `FiniteNearbyVanishingStalkActionStatement`, with
  the quantifiers over `k`, `X` and `f` and their instance arguments moved in front.
- `FiniteNearbyStalkActionReductionStatement`: `StrictChartNearbyConstructibleStatement`
  implies `FiniteNearbyStalkActionStatement`, both in the same universe `u`.

## Provenance

### Finiteness of the nearby cycles

`StrictChartNearbyConstructibleStatement` is SGA 4½, *Th. finitude*, Théorème 3.2, p. 244, for
the strict charts. There `S` is a strictly local trait (the spectrum of a henselian discrete
valuation ring with separably closed residue field), `X` is of finite type over `S`, and the
nearby cycles `RᵠΨ(F) = i^* Rᵠj̄_*(j̄^* F)` of a constructible sheaf `F` on `X` are formed with
the geometric generic point `η̄` (a separable closure of the generic point) and
`j̄ : X_η̄ ⟶ X`. The theorem says that the `RᵠΨ(F)` are constructible. The coefficients are
those fixed at the start of the exposé, p. 233: a left noetherian ring killed by an integer
invertible on `S`.

The proposition matches this setting as follows.

- For a finite field `k`, `R^nr` is a strictly henselian discrete valuation ring. These are the
  Library instances `isDiscreteValuationRing_endStrictRing` and
  `isStrictlyHenselianLocalRing_endStrictRing` (module
  `Langlands.Correspondence.Laumon.StrictTargetTraitStructure`). `Ω_s` is a separable closure
  of its fraction field.
- `X^nr` is of finite type over `Spec R^nr`: the structure map is locally of finite type and
  quasi-compact.
- `T` is a finite commutative ring, so it is noetherian and killed by its characteristic `m`.
  `R^nr` has characteristic `p = ringChar k` on both fibres, so `m` is invertible on `Spec R^nr`
  exactly when `p` is a unit in `T`.
- `Ψ = Li^* Rj_* Lj^*` is the derived form of `i^* Rj̄_* j̄^*`.

Théorème 3.2 is stated for one constructible sheaf. The proposition is its form for bounded
complexes. It uses besides that, for a sheaf `F`, the sheaves `RᵠΨ(F)` vanish for `q` above a
bound that depends only on `X^nr` (finite cohomological dimension of `Ψ`). The weil-conjectures
theorems below include this form.

weil-conjectures proves this form for models over the standard strictly local trait
`Spec k'⟦t⟧` (`AlgebraicGeometry.trait k'`) of a separably closed field `k'`. Two theorems of
its module `TraceFormula.Specialization.NearbyFinitenessTorsionModels` do this, and their
docstrings cite Théorème 3.2. Both concern a nearby-cycles model `M` of a scheme `X` with
`NearbyCyclesModel.IsTraitModel`. That predicate asks for a map `q : M.total ⟶ Spec k'⟦t⟧`
that is locally of finite type, quasi-compact and separated, such that `M.j` is the base change
of `q` along the geometric generic point `Spec (Frac k'⟦t⟧)^alg ⟶ Spec k'⟦t⟧` and `M.i` is its
base change along the closed point `Spec k' ⟶ Spec k'⟦t⟧`. It puts no condition on the
identification `M.ε : M.generic ⟶ X` of the model with its source `X`. The two theorems have
different scopes.

- `NearbyCyclesModel.boundedConstructible_geometricNearbyCycles_obj_of_finite` takes a bounded
  constructible complex `B` on the total space `M.total`. It concludes that the geometric
  nearby cycles `Li^* Rj_* Lj^*(B)` are bounded constructible. These are the nearby cycles of
  the model `M.geometric`, whose source is `M.total` and whose identification is `ε = M.j`.
- `NearbyCyclesModel.preservesBoundedConstructible_of_isTraitModel_of_finite` concludes
  `M.PreservesBoundedConstructible`, a statement about all bounded constructible complexes on
  the source `X`. It has the additional premise `∃ e : M.total ⟶ X, M.j ≫ e = M.ε`. The model
  used below over the completed trait is a self model `selfNearbyModel j i`
  (`Langlands.Correspondence.Laumon.VanishingCycles`): its source is its total space and its
  identification is `ε = j`. So `e = 𝟙 _` satisfies the premise. The same holds for
  `traitNearbyModel ι f`.

Both theorems have the same coefficient hypotheses. `T` is a finite commutative ring with the
discrete topology. There is a prime `p` with `p ∣ m` for every natural number `m` whose image
in `k'` is zero, and `p` is a unit in `T`. Finally there is an instance
`HasInvertibleExponent (ULift T) (Spec k')`: some positive integer that kills `ULift T` is a
unit on `Spec k'`. Here `k' = k̄` has characteristic `p = ringChar k`, a prime, so the
divisibility condition holds for this `p`. The proposition assumes that `p` is a unit in `T`.
The instance follows from this by `AlgebraicGeometry.HasInvertibleExponent.spec_of_charP`
(module `SixFunctors.Etale.Derived.SepClosedCohomology`): the characteristic of the finite ring
`ULift T` is then not divisible by `p`, so it is a unit in `k̄`.

`R^nr` is not of the form `k'⟦t⟧`, since it is not complete.
`StrictChartNearbyConstructibleStatement` reaches the scope of these theorems by three exchanges
of nearby cycles, each an isomorphism for the coefficients and inputs here.

- A strict chart is covered by finitely many affine opens, which are separated, and `Ψ` commutes
  with restriction to an open of the total space
  (`NearbyCyclesModel.isIso_pullbackExchange_restrictHom`).
- The separable closure `Ω_s` is replaced by an algebraic closure (the Library statement
  `NearbyGenericFibreComparisonStatement`, proved by `nearbyGenericFibreComparison_spec`).
- The trait `R^nr` is replaced by its completion `k̄⟦t⟧`, the ring of the standard complete
  trait `AlgebraicGeometry.trait k̄`. This uses SGA 4½, *Th. finitude*, Proposition 3.7, p. 247,
  in the weil-conjectures form `isIso_pullbackExchange_app_of_isPullback_trait_finite`. The
  Library theorem `isIso_algebraicTraitNearbyModel_pullbackExchange` (module
  `Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof`) applies it to strict charts
  whose structure map is separated, locally of finite type and quasi-compact. It concerns a
  morphism of models from a self model `selfNearbyModel j i` over the new trait, whose total
  space is the base change of the strict chart, to `algebraicTraitNearbyModel ι f`.

The proposition is stated for every ring `A` and map `ι`, the generality of the strict charts of
`Langlands.Correspondence.Laumon.NearbyCycles`. The reduction below uses it for
`A = endRing k` and `ι = endStrictRingHom k`.

### The finite nearby stalks

`FiniteNearbyStalkActionStatement` is part of the continuity of the Galois action of SGA 7
XIII, 1.3.2 (1.3.2.2), p. 94, on the stalks of the nearby cycles of 2.1.1, pp. 98–99. The
section "The finite level" of `Langlands/Correspondence/Laumon/NearbyCycleContinuity.md` gives
its classical setting.

### The reduction

`FiniteNearbyStalkActionReductionStatement` is derived content. It isolates the one input of
`FiniteNearbyStalkActionStatement` that is a large theorem, the finiteness of `Ψ`, from the rest
of the argument. That argument is the following. It specializes the weil-conjectures and Library
theorems that `NearbyCycleContinuity.md` names in its section "The finite level".

1. *Finiteness.* `strictChartStructure ι f` is the base change of `f` along
   `Spec R^nr ⟶ Spec R`, so it is locally of finite type and quasi-compact when `f` is. The
   pullback of `B` to `X^nr` is bounded constructible
   (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`), so `Ψ(B)` is bounded
   constructible by `StrictChartNearbyConstructibleStatement`. Its pullback to the point
   `x : Spec k̄ ⟶ strictChartSpecial ι f` is bounded constructible by the same theorem. The
   module objects on the separably closed point `Spec k̄` are the condensed modules
   (`AlgebraicGeometry.ProEtale.isEquivalence_mapMod_upperStarFromPoint`), on which the
   sections at the point are exact. So the cohomology of the stalk complex of a bounded
   constructible complex of `T`-modules is finite.
2. *Inertia.* `NearbyCyclesModel.exists_forall_homology_galoisLayerAction_eq_id_of_isGenerated`,
   applied to `strictChartModel ι f` with `Ω = Ω_s`, gives an open subgroup of `I` that acts
   trivially on the cohomology sheaf `Hⁿ(Ψ(B))`. Its generation hypothesis comes from
   `isGeneratedByFinitelyPresentable_homology_of_boundedConstructible`. On `I` the action of
   `galoisLayerAction` is that of `nearbyCyclesAction`, by the fourth conjunct of the second
   part of the Library statement `NearbyStalkGaloisStatement` (proved by `nearbyStalkGalois`).
   Pullback of module objects is exact (`preservesFiniteLimits_upperStar`), so the same open
   subgroup of `I` acts trivially on `Hⁿ(Ψ(B)_x)`. The input hypothesis of the theorem, that the
   restriction to the generic fibre is bounded below of étale origin, comes from
   `boundedConstructible_iff_of_finite`, which identifies bounded constructibility over a finite
   discrete ring with that of the corresponding étale complex.
3. *The whole group.* The unit and composition laws of `rationalNearbyStalkAction` are the
   Library statement `RationalNearbyStalkGaloisStatement` (proved by
   `rationalNearbyStalkGalois`). So `G` acts on the finite set `Hⁿ(Ψ(B)_x)`, and the kernel of
   the action of `I` is open in `I`. The quotient `G/I ≅ Gal(k̄/k)` is procyclic
   (`Langlands.Galois.FiniteField.profiniteEquivalence`). For an action of a profinite group
   on a finite set whose restriction to a closed normal subgroup with procyclic quotient has
   open kernel, the kernel is open. This gives `IsDiscreteContinuousAction`.

The Lean statements do not depend on this argument.

## External declarations

The weil-conjectures commit is `a25955cde4f85f67bef3149a6efc3efe20c22132`. There `#print axioms`
reports `[propext, Classical.choice, Quot.sound]` for the three propositions of this module and
for every declaration named on this page, with these exceptions:

- the Library definition `IsDiscreteContinuousAction` reports `[propext, Quot.sound]`;
- the Mathlib declarations `Finite`, `IsUnit`, `CategoryTheory.Mod` and the category `Ab` depend
  on no axioms.

The propositions use the following declarations.

- From the Library: `endRing`, `endField`, `endGenericClosure`, `endStrictRing`,
  `endStrictRingHom`, `endResidue` and `endStrictTrait` (`Langlands.Correspondence.Laumon.Traits`);
  `strictChart`, `strictChartStructure`, `strictChartSpecial`, `traitNearbyModel`,
  `rationalStrictChartPoint`, `arithmeticNearbyStalkComplex` and `rationalNearbyStalkAction`
  (`Langlands.Correspondence.Laumon.NearbyCycles`); `nearbyStalkCohomology` and
  `IsDiscreteContinuousAction` (`Langlands.Correspondence.Laumon.NearbyCycleContinuity`).
- From weil-conjectures, with module names given without their prefix `WeilConjectures`:
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.PreservesBoundedConstructible`
  (`SixFunctors.NearbyCycles.BoundedConstructible`),
  `AlgebraicGeometry.ProEtale.boundedConstructible`
  (`ConstructibleSheaf.ProEtaleModule.DerivedCategory`),
  `AlgebraicGeometry.ProEtale.condensedRingObj` (`SixFunctors.ProEtale.ModuleObject.Basic`),
  `Profinite.continuousMapRingObj` (`CategoryTheory.RingObjects.Condensed.ContinuousMap`) and
  the local instance `HasDerivedCategory.ofIsGrothendieckAbelian`
  (`CategoryTheory.GrothendieckAbelian.HasDerivedCategory`), installed with priority 20000 by the
  `attribute [local instance 20000]` line. The `attribute [-instance]` line removes the monoidal
  instances `CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric`
  (`CategoryTheory.ProEtaleCoefficients.RegularScalarExtensionMultiplication`) from instance
  search in this file, as in `Langlands.Correspondence.Laumon.NearbyCycles`. The other
  weil-conjectures constants in the elaborated types are instances that instance search selects
  (monoidal, abelian and Grothendieck abelian structures of the sheaf and module-object
  categories, sheafification) and auxiliary proof terms.
- From Mathlib: `AlgebraicGeometry.LocallyOfFiniteType`, `AlgebraicGeometry.QuasiCompact`,
  `AlgebraicGeometry.Spec`, `AlgebraicGeometry.Scheme.ProEt.topology`, `CategoryTheory.Sheaf`,
  `CategoryTheory.Mod`, `DerivedCategory`, `DerivedCategory.homologyFunctor`, `ringChar`,
  `IsUnit`, `Finite`, `DiscreteTopology`, `IsTopologicalRing` and the Krull topology
  `krullTopology` on `Gal(Ω_s/K')`.

The section "Provenance" cites the following declarations. No declaration of this module uses
them.

- From weil-conjectures, in `AlgebraicGeometry.ProEtale.CondensedRing`:
  `NearbyCyclesModel.boundedConstructible_geometricNearbyCycles_obj_of_finite` and
  `NearbyCyclesModel.preservesBoundedConstructible_of_isTraitModel_of_finite`
  (`TraceFormula.Specialization.NearbyFinitenessTorsionModels`),
  `NearbyCyclesModel.IsTraitModel` (`TraceFormula.Specialization.TraitModel`),
  `NearbyCyclesModel.geometric` (`TraceFormula.Specialization.TraitModelRestrict`),
  `NearbyCyclesModel.isIso_pullbackExchange_restrictHom`
  (`TraceFormula.Specialization.TraitModelRestrict`),
  `isIso_pullbackExchange_app_of_isPullback_trait_finite`
  (`SixFunctors.NearbyCycles.TraitChangeFiniteCoefficient`),
  `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`
  (`SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar`),
  `preservesFiniteLimits_upperStar` (`SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs`),
  `NearbyCyclesModel.exists_forall_homology_galoisLayerAction_eq_id_of_isGenerated`
  (`SixFunctors.NearbyCycles.GaloisContinuityGenerated`),
  `NearbyCyclesModel.galoisLayerAction` (`SixFunctors.NearbyCycles.GaloisAction`),
  `isGeneratedByFinitelyPresentable_homology_of_boundedConstructible`
  (`SixFunctors.ProEtale.ModuleObject.FiniteComparison.ConstructibleGenerated`) and
  `boundedConstructible_iff_of_finite`
  (`SixFunctors.ProEtale.ModuleObject.FiniteComparison.BoundedConstructibleFinite`).
- From weil-conjectures, elsewhere: `AlgebraicGeometry.trait`,
  `AlgebraicGeometry.traitGenericPoint` and `AlgebraicGeometry.traitClosedPoint`
  (`TraceFormula.Specialization.Trait`), `AlgebraicGeometry.HasInvertibleExponent`
  (`AlgebraicGeometry.InvertibleExponent`), `AlgebraicGeometry.HasInvertibleExponent.spec_of_charP`
  (`SixFunctors.Etale.Derived.SepClosedCohomology`) and
  `AlgebraicGeometry.ProEtale.isEquivalence_mapMod_upperStarFromPoint`
  (`SixFunctors.ProEtale.ModuleObject.SepClosedPoint`).
- From the Library: `isDiscreteValuationRing_endStrictRing` and
  `isStrictlyHenselianLocalRing_endStrictRing`
  (`Langlands.Correspondence.Laumon.StrictTargetTraitStructure`),
  `NearbyGenericFibreComparisonStatement` and `algebraicTraitNearbyModel`
  (`Langlands.Correspondence.Laumon.NearbyGenericFibre`), `selfNearbyModel`
  (`Langlands.Correspondence.Laumon.VanishingCycles`), `nearbyGenericFibreComparison_spec`
  (`Langlands.Correspondence.Laumon.NearbyGenericFibreProof`),
  `isIso_algebraicTraitNearbyModel_pullbackExchange`
  (`Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof`), `strictChartModel`,
  `nearbyCyclesAction`, `NearbyStalkGaloisStatement` and `RationalNearbyStalkGaloisStatement`
  (`Langlands.Correspondence.Laumon.NearbyCycles`), `nearbyStalkGalois`
  (`Langlands.Correspondence.Laumon.NearbyCyclesGaloisProof`), `rationalNearbyStalkGalois`
  (`Langlands.Correspondence.Laumon.NearbyCyclesRationalGaloisProof`) and
  `Langlands.Galois.FiniteField.profiniteEquivalence`
  (`Langlands.Galois.FiniteField.ComparisonProof`).
