# Finite nearby and vanishing stalks from their two inputs

The module `Langlands.Correspondence.Laumon.FiniteVanishingStalkReductionProof` proves
`FiniteNearbyVanishingStalkActionReductionStatement`
([statement](FiniteVanishingStalkReductionStatement.md)) as
`Langlands.Henniart.Laumon.finiteNearbyVanishingStalkActionReduction`. The statement says that
`StrictChartNearbyConstructibleStatement` and `StrictChartVanishingMapsInertiaStatement` together
imply `FiniteNearbyVanishingStalkActionStatement` (module
`Langlands.Correspondence.Laumon.NearbyCycleContinuity`).

- The first premise says that the nearby cycles of strict charts preserve bounded constructible
  complexes with finite coefficients.
- The second premise gives, for a finite field `k` and a chart `f : X ⟶ Spec (endRing k)` that is
  locally of finite type and quasi-compact, maps `S` on the vanishing cycles that are functorial,
  equivariant and coefficient-compatible. At finite levels, an open subgroup of the inertia group
  acts through `S` trivially on the cohomology sheaves of the vanishing cycles
  (`IsFiniteVanishingInertiaTrivial S`).
- The conclusion has two parts. The first is the statement for the nearby cycles, which the
  module `Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof` proves from the first
  premise. The second says that the chart has a compatible system `S'` of maps on its vanishing
  cycles (`S'.IsSystem`) such that, at finite levels, the stalk cohomology of `Φ(B)` at the lift
  of a rational point is finite and each orbit map of the action of `Gal(Ω_s/K)` on it is
  locally constant (`IsFiniteVanishingStalkContinuous S'`).

## Notation

As in the statement: `G = Gal(Ω_s/K)` with `Ω_s = endGenericClosure k` and `K = endField k`, and
`I = (endUnramifiedField k).fixingSubgroup` is the inertia group. For a chart `f` of the end trait,
`ι = endStrictRingHom k`, `s_σ = strictChartSpecialGalois f σ _` is the automorphism of the
special fibre `X^nr_s` induced by `σ`, and `x = rationalStrictChartPoint x₀ hx₀` is the lift of a
rational point `x₀` of the special fibre. `Φ(B) = vanishingCycles Λ f B`. The finite levels are
the coefficient rings `Λ = Profinite.continuousMapRingObj T` for a finite discrete ring `T`.
`pointStalkCohomology Λ f C x n` is the `n`-th cohomology of the stalk coefficient complex of a
complex `C` on `X^nr_s` at `x`, and `rationalPointStalkAction Λ C act x₀ hx₀ σ` is the action of
`σ` on that complex induced by maps `act σ : L(s_σ)^* C ⟶ C`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

The group:

- `isDiscreteContinuousAction_of_isOpen_subgroup`: for `k` finite, let `ρ σ : M ⟶ M` be a family of
  endomorphisms of a finite module with `ρ 1 = 𝟙` and `ρ (σ * τ) = ρ τ ≫ ρ σ`. Suppose an open
  subgroup `U` of `G` is such that every element of `U` lying in `I` acts as the identity. Then
  every orbit map of `ρ` is locally constant (`IsDiscreteContinuousAction ρ`).

The stalk action:

- `pointStalkCohomology_eq_pointSectionsCohomology`: `pointStalkCohomology Λ f C x n` is
  `pointSectionsCohomology Λ (Lx^* C) n` (module
  `Langlands.Correspondence.Laumon.FiniteStalkSections`), by definition.
- `isDiscreteContinuousAction_homology_rationalPointStalkAction`: if the `n`-th stalk cohomology
  of `C` at `x` is finite, the maps `act` satisfy the unit and composition laws in the form of
  the second and third conjuncts of `IsVanishingCyclesAction`, and the elements of an open
  subgroup `U` lying in `I` act trivially on that cohomology, then each orbit map of the action
  of `G` on it is locally constant.

Finite levels:

- `boundedConstructible_chartVanishingCycles`: if the nearby cycles `traitNearbyModel ι f` of a
  strict chart preserve bounded constructible complexes with coefficients `T`
  (`NearbyCyclesModel.PreservesBoundedConstructible`), then the third vertex
  `chartVanishingCycles Λ f K` of the vanishing-cycles triangle of a bounded constructible `K` is
  bounded constructible.
- `finite_vanishingStalkCohomology`: under the same hypothesis, for `f` over `endRing k` with `k`
  finite and `B` bounded constructible on `X`, the stalk cohomology
  `pointStalkCohomology Λ f Φ(B) x n` is finite.
- `homology_rationalPointStalkAction_eq_id_of_mem_inertia`: for `σ ∈ I` and a proof `es` of
  `s_σ = 𝟙`, if the endomorphism `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` given by `act σ` induces the
  identity on the `n`-th cohomology sheaf of `C`, then `σ` acts as the identity on the `n`-th
  stalk cohomology at `x`.
- `forall_homology_rationalPointStalkAction_vanishingCycles_eq_id`: for maps
  `S : VanishingCyclesMaps ι f`, if the elements of `U` lying in `I` act trivially on `Hⁿ(Φ(B))`
  through `S.act` in the form of `IsVanishingInertiaTrivial`, they act trivially on the `n`-th
  stalk cohomology of `Φ(B)` at `x`.

The laws of the action on the vanishing cycles:

- `IsVanishingCyclesAction.mul_law`: the composition law, the third conjunct of
  `IsVanishingCyclesAction Λ f B φ`, restated for a general chart `f : X ⟶ Spec A` and map
  `ι : A →+* endStrictRing k`. The restated proposition differs from the conjunct only in proofs.
- `IsVanishingCyclesAction.unit_law`: the unit law, the second conjunct, for `f` over `endRing k`
  and `ι = endStrictRingHom k`.

Continuity:

- `finite_and_isDiscreteContinuousAction_of_isVanishingCyclesAction`: for maps `φ` on `Φ(B)` with
  `IsVanishingCyclesAction Λ f B φ`, if the `n`-th stalk cohomology of `Φ(B)` at `x` is finite and
  the elements of an open subgroup `U` lying in `I` act trivially on it, then it is finite and
  each orbit map of the action is locally constant. This is the condition that
  `IsFiniteVanishingStalkContinuous` asks at each finite level, rational point and degree.
- `isFiniteVanishingStalkContinuous_of`: if the nearby cycles of the chart preserve bounded
  constructible complexes at every finite level `T` with `ringChar k` invertible in `T`, then
  maps `S` with `IsVanishingCyclesAction Λ f B (S.act Λ B)` for all `Λ` and `B` and with
  `IsFiniteVanishingInertiaTrivial S` satisfy `IsFiniteVanishingStalkContinuous S`.

Systems:

- `VanishingCyclesMaps.exists_isSystem_act_eq`: for a general chart, maps `S` with
  `S.IsFunctorial`, `S.IsEquivariant` and `S.IsCoefficientCompatible` give a system `S'` with
  `S'.IsSystem` and `S'.act = S.act`.
- `IsFiniteVanishingInertiaTrivial.of_act_eq`: `IsFiniteVanishingInertiaTrivial` passes between
  maps with the same field `act`.
- `preservesBoundedConstructible_of_strictChartNearbyConstructible`:
  `StrictChartNearbyConstructibleStatement` specialized to `A = endRing k` and
  `ι = endStrictRingHom k`.

The reduction:

- `finiteNearbyVanishingStalkActionReduction : FiniteNearbyVanishingStalkActionReductionStatement`.

## Proofs

**The group.** For a finite module `M`, `Module.End R M` injects into the functions `M → M`, so it
and its group of units are finite. `ρ` is a monoid homomorphism `endMonoidHomOfLaws ρ h1 hmul`
from `G` to `Module.End R M`. By `toHomUnits_endMonoidHomOfLaws_eq_one_iff` (module
`Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof`), the kernel of its composite
with `MonoidHom.toHomUnits` is the set `{σ | ρ σ = 𝟙}`. That kernel is open by
`isOpen_ker_of_forall_mem_fixingSubgroup` (module
`Langlands.Correspondence.Laumon.EndConstantsGalois`), applied to `U`. That theorem uses that
`G` maps onto the absolute Galois group of the finite field of constants with kernel `I`, and
that this group has a dense cyclic subgroup. `isDiscreteContinuousAction_of_isOpen` of
`Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof` concludes.

**The stalk action.** The unit and composition laws of the action on `Hⁿ` of the stalk complex
are `homology_rationalPointStalkAction_one` and `homology_rationalPointStalkAction_mul` (module
`Langlands.Correspondence.Laumon.PointStalkGalois`). The group lemma applies to them.

**Finite levels.** The pullback `K` of `B` to the strict chart is bounded constructible
(`boundedConstructible_leftDerivedUpperStar_obj_of_scheme` of weil-conjectures, for the
projection `strictChartProjection ι f`). In the triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶`
(`chartVanishingTriangle`), distinguished by `chosenCoconeTriangle_distinguished` (module
`Langlands.Correspondence.Laumon.VanishingCycles`), the first vertex is bounded constructible
by the same theorem and the second by hypothesis. With finite discrete coefficients the bounded
constructible complexes form a triangulated subcategory. Instance search finds this as
`isTriangulated_boundedConstructible_of_finite` of weil-conjectures. Mathlib's
`ObjectProperty.ext_of_isTriangulatedClosed₃` then gives the third vertex. The pullback of
`Φ(B)` to the point `x` is again bounded constructible, and
`finite_pointSectionsCohomology_of_boundedConstructible` (module
`Langlands.Correspondence.Laumon.FiniteStalkSections`) gives finiteness on the separably
closed field `R^nr/(t)` (`isField_strictResidueRing`, `isSepClosed_strictResidueRing` of the
module `Langlands.Correspondence.Laumon.NearbyStalkInertia`).

For the inertia statement, `homology_rationalPointStalkAction_eq_of_mem_inertia` (module
`Langlands.Correspondence.Laumon.PointStalkGalois`) writes the action of `σ` on `Hⁿ` of the stalk
complex as `pointSectionsCohomologyMap` of `Lx^*` of the endomorphism. That endomorphism acts
trivially on `Hⁿ` of `C`, so `Lx^*` of it acts trivially on `Hⁿ` of `Lx^* C`
(`homology_leftDerivedUpperStar_map_eq_id`, module
`Langlands.Correspondence.Laumon.NearbyStalkInertia`). Then `pointSectionsCohomologyMap_eq_id`
(module `Langlands.Correspondence.Laumon.FiniteStalkSections`) shows that the induced map is the
identity. For the vanishing cycles, the proof of `s_σ = 𝟙` is
`strictChartSpecialGalois_of_mem_fixingSubgroup` (module
`Langlands.Correspondence.Laumon.NearbyCyclesGaloisChart`), at which the hypothesis is
instantiated.

**The laws.** The proof of `IsVanishingCyclesAction.mul_law` takes the elements and proofs, takes
the proof `e` of `s_σ ≫ s_σ' = s_{σσ'}` and the equation from the third conjunct, and closes the
goal with `exact_mod_proofs` (module `Langlands.Tactic.ExactModProofs`). The restated equation
and the conjunct differ only in auxiliary proofs inside the types, so they are definitionally
equal. The kernel check of `exact` does not finish, and `exact_mod_proofs` builds a term whose
check compares only the differing proofs. The statement is general in `A` and `ι`, as
`IsVanishingCyclesAction` is. Stated directly at `endRing k`, it would contain the commutative
semiring structure of `endRing k` found by a different instance path than the one obtained by
specializing `IsVanishingCyclesAction`, and the syntactic comparison of `exact_mod_proofs`
fails there. `IsVanishingCyclesAction.unit_law` is the second
conjunct itself.

**Continuity.** `finite_and_isDiscreteContinuousAction_of_isVanishingCyclesAction` applies
`isDiscreteContinuousAction_homology_rationalPointStalkAction` to the two laws.
`isFiniteVanishingStalkContinuous_of` fixes `T`, `B`, `x₀` and `n` and takes the open subgroup
`U` given by `IsFiniteVanishingInertiaTrivial S`. Finiteness comes from
`finite_vanishingStalkCohomology`, and the trivial action of `U ∩ I` from
`forall_homology_rationalPointStalkAction_vanishingCycles_eq_id`.

**Systems.** The proof of `exists_isSystem_act_eq` repeats the end of the proof of
`vanishingCyclesTriangleReduction` (module
`Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction`). By the specialization clause
of `nearbyGenericFibreComparison_spec` (module
`Langlands.Correspondence.Laumon.NearbyGenericFibreProof`) and
`exists_chartVanishingTriangle_hom_algebraic`, there is for each `Λ` and `K` a morphism of
triangles `θ` from `chartVanishingTriangle Λ f K` to `algebraicChartVanishingTriangle Λ f K` whose
first component is the identity and whose second is `nearbyGenericFibreComparison Λ ι f K`. One
such `θ` is chosen. `S'` keeps the fields `map`, `act` and `coeff` of `S` and takes `θ.hom₃` as
its generic-fibre comparison. It inherits the three conditions of `S`, which do not involve the
comparison, and `VanishingCyclesMaps.isGenericCompatible_of` gives `S'.IsGenericCompatible`. The
proof of `IsFiniteVanishingInertiaTrivial.of_act_eq` splits both structures into their fields and
substitutes the equation of the fields `act`; the property then holds for `S'` as it does for `S`.

**The reduction.** Given the two premises, a finite field `k` and a chart `f`, the first part of
the conclusion is `finiteNearbyStalkActionReduction` (module
`Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof`) applied to the first premise.
For the second part, take `S` from the second premise and `S'` from `exists_isSystem_act_eq`. The
action laws `IsVanishingCyclesAction Λ f B (S'.act Λ B)` are the first conjunct of
`S'.IsEquivariant`, a component of `S'.IsSystem`. `IsFiniteVanishingInertiaTrivial S'` comes from
`of_act_eq`, and `isFiniteVanishingStalkContinuous_of` applies, with the finiteness of the nearby
cycles from `preservesBoundedConstructible_of_strictChartNearbyConstructible`.

## External declarations

The weil-conjectures commit is `a25955cde4f85f67bef3149a6efc3efe20c22132`. With module names given
without their prefix `WeilConjectures`, the module uses from it, in the namespace
`AlgebraicGeometry.ProEtale.CondensedRing`, `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`
(`SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar`),
`isTriangulated_boundedConstructible_of_finite`
(`SixFunctors.ProEtale.ModuleObject.FiniteComparison.BoundedConstructibleFinite`, through instance
search), `NearbyCyclesModel.PreservesBoundedConstructible`
(`SixFunctors.NearbyCycles.BoundedConstructible`), `leftDerivedUpperStarId`
(`SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`) and
`leftDerivedUpperStarCompOfEq` (`SixFunctors.NearbyCycles.HomComp`); and
`AlgebraicGeometry.ProEtale.boundedConstructible`
(`ConstructibleSheaf.ProEtaleModule.DerivedCategory`). `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for every declaration of this module.
