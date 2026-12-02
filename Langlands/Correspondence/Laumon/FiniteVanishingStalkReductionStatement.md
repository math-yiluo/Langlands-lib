# Finite vanishing stalks from the inertia action on the vanishing cycles

The module `Langlands.Correspondence.Laumon.FiniteVanishingStalkReductionStatement` defines two
properties of a family of maps on the vanishing cycles of a chart of the end trait, and two
propositions. It states the propositions and does not prove them.

- `IsVanishingInertiaTrivial Λ S B n` says that an open subgroup of the inertia group acts
  trivially, through the maps `S.act`, on the `n`-th cohomology sheaf of the vanishing cycles
  `Φ(B)`.
- `IsFiniteVanishingInertiaTrivial S` says this at every finite coefficient level, for every
  bounded constructible input and every degree.
- `StrictChartVanishingMapsInertiaStatement` says that a chart of finite type of the end trait
  has functorial, equivariant and coefficient-compatible maps on its vanishing cycles with
  `IsFiniteVanishingInertiaTrivial`.
- `FiniteNearbyVanishingStalkActionReductionStatement` says that
  `StrictChartNearbyConstructibleStatement` and `StrictChartVanishingMapsInertiaStatement`
  together imply the Library statement `FiniteNearbyVanishingStalkActionStatement` of
  `Langlands.Correspondence.Laumon.NearbyCycleContinuity`.

## Notation

As in `Langlands.Correspondence.Laumon.NearbyCycleContinuity`: `k` is a field (finite in the
two propositions), `K' = endField k`, `Ω_s = endGenericClosure k` its separable closure and
`G = Gal(Ω_s/K')` with its Krull topology. `R = endRing k` is the ring of the end trait,
`R^nr = endStrictRing k` its strict henselization with fraction field
`K^nr = endUnramifiedField k`, and `I = Gal(Ω_s/K^nr)`, the subgroup
`(endUnramifiedField k).fixingSubgroup` of `G`, is the inertia group.

For a chart `f : X ⟶ Spec R` the map is `ι = endStrictRingHom k`, the strict chart is
`X^nr = strictChart ι f` and its special fibre is `strictChartSpecial ι f`. Every `σ ∈ G`
preserves `ι` (`strictRingGalois_comp_endStrictRingHom σ`), and
`s_σ = strictChartSpecialGalois f σ _` is the automorphism of the special fibre that `σ` induces.
For `σ ∈ I` it is the identity (`strictChartSpecialGalois_of_mem_fixingSubgroup`).

The coefficients are a condensed commutative ring `Λ`. At the finite levels `Λ` is
`Profinite.continuousMapRingObj T` for a finite ring `T` with the discrete topology, and a
complex of sheaves of `T`-modules on a scheme `Y` is an object of the derived category of
module objects over `condensedRingObj (Profinite.continuousMapRingObj T) Y` on the pro-étale
site of `Y`. `boundedConstructible` is the condition of being bounded with constructible
cohomology sheaves.

The vanishing cycles `Φ(B) = vanishingCycles Λ f B` of a complex `B` on `X` are those of the
module `Langlands.Correspondence.Laumon.VanishingCycles`: the third vertex of the chosen
vanishing-cycles triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶` (`chartVanishingTriangle`) of the pullback
`K` of `B` to `X^nr`. A structure `S : VanishingCyclesMaps ι f` of that module carries maps on
these cones; its field `S.act Λ B σ hσ : L(s_σ)^* Φ(B) ⟶ Φ(B)` is the arithmetic action.

## The definitions

- `IsVanishingInertiaTrivial Λ S B n`, for `S : VanishingCyclesMaps (endStrictRingHom k) f`, a
  complex `B` on `X` and an integer `n`: there is a subgroup `U` of `G`, open in `G`, with the
  following property. For every `σ ∈ U` that lies in `I` and every proof `e` of `s_σ = 𝟙`, the
  composite

  `Φ(B) ≅ L(𝟙)^* Φ(B) = L(s_σ)^* Φ(B) ⟶ Φ(B)`

  induces the identity on the `n`-th cohomology sheaf `Hⁿ(Φ(B))`
  (`DerivedCategory.homologyFunctor _ n`). Here the first map is the inverse of the unit
  isomorphism `leftDerivedUpperStarId`, the second is transport (`eqToHom`) along `e`, and the
  third is `S.act Λ B σ` at the proof `strictRingGalois_comp_endStrictRingHom σ` that `σ`
  preserves `ι`. An equation between morphisms is a proposition, so all proofs `e` are equal,
  and for `σ ∈ I` one exists. So the condition is about one endomorphism of `Φ(B)` for each
  `σ ∈ U ∩ I`, and it says that the open subgroup `U ∩ I` of `I` acts trivially on `Hⁿ(Φ(B))`.
  The elements of `U` outside `I` play no role.
- `IsFiniteVanishingInertiaTrivial S`: for every finite commutative ring `T` with the discrete
  topology (a topological ring) in which the characteristic of `k` is a unit, every bounded
  constructible complex `B` of sheaves of `T`-modules on `X` and every integer `n`,
  `IsVanishingInertiaTrivial (Profinite.continuousMapRingObj T) S B n` holds. The subgroup `U`
  may depend on `T`, `B` and `n`.

## The propositions

- `StrictChartVanishingMapsInertiaStatement`: take a finite field `k` and a chart
  `f : X ⟶ Spec R` that is locally of finite type and quasi-compact. Then there is
  `S : VanishingCyclesMaps (endStrictRingHom k) f` with `S.IsFunctorial`, `S.IsEquivariant`,
  `S.IsCoefficientCompatible` and `IsFiniteVanishingInertiaTrivial S`. The first three
  conditions are those of the Library statement `VanishingCyclesMapsStatement` (module
  `Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement`), which asks for
  such maps on every chart. The proposition adds the inertia condition, for the charts of
  finite type of the end trait. It does not ask for `S.IsGenericCompatible`, the fourth
  conjunct of `S.IsSystem`.
- `FiniteNearbyVanishingStalkActionReductionStatement`:
  `StrictChartNearbyConstructibleStatement` implies that
  `StrictChartVanishingMapsInertiaStatement` implies `FiniteNearbyVanishingStalkActionStatement`,
  all in the same universe `u`. The first premise is the finiteness of the nearby cycles of
  strict charts at finite levels, stated in the module
  `Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement`.

## Provenance

### Continuity of the inertia action on the vanishing cycles

The inertia condition is the continuity of the Galois action on the vanishing cycles in SGA 7
XIII. In 1.1.1, p. 87, `Y` is a scheme over a field with separable closure `k̄`,
`Ȳ = Y ⊗ k̄`, and a profinite group acts on a sheaf on `Ȳ` compatibly with its action on `Ȳ`.
Définition 1.1.2, p. 87, says that the action is continuous if for every quasi-compact `U`
étale over `Y` the group acts continuously on the discrete set of sections over `Ū = U ⊗ k̄`.
By Construction 1.2.4, p. 91, a sheaf on the topos `Y ×_s η` is a sheaf on `Y ⊗ s̄` with such a
continuous action of `Gal(η̄/η)`. In 2.1.1, pp. 98–99, the nearby and vanishing cycles `RΨ` and
`RΦ` are complexes on `Y_s ×_s η`, so the action of the Galois group on their cohomology
sheaves is continuous in this sense.

Here the strict chart already lies over `R^nr`, and its special fibre over the residue field
`k̄` of `R^nr`. The inertia group `I` acts trivially on the special fibre, so its elements act
on the sheaf `Hⁿ(Φ(B))` by sheaf endomorphisms, the ones of `IsVanishingInertiaTrivial`. For a
finite ring `T` and a bounded constructible `B`, the sheaf `Hⁿ(Φ(B))` is constructible. SGA 4½,
*Th. finitude*, Théorème 3.2, p. 244, says that the nearby cycle sheaves `RⁱΨ` of a
constructible sheaf are constructible. For a bounded complex the hypercohomology spectral
sequence, which in a fixed degree has finitely many nonzero terms, gives the constructibility of
each cohomology sheaf `Hⁿ(Ψ(B))`. The sheaf `Hⁿ(Φ(B))` sits in the long exact cohomology
sequence of the triangle (1.4.2.2) of SGA 7 XIII, pp. 97–98, between a cokernel and a kernel of
maps of constructible sheaves, and constructible sheaves are closed under kernels, cokernels and
extensions. Théorème 3.2 does not give the boundedness of `Ψ(B)`, which needs a bound on
cohomological dimension; in the reduction below the boundedness is part of the premise
`StrictChartNearbyConstructibleStatement`. A constructible sheaf of `T`-modules on a
quasi-compact quasi-separated scheme is generated by finitely many sections over quasi-compact
étale opens. If the action is continuous in the sense of 1.1.2, each of these sections has an
open stabilizer, and the intersection of these stabilizers in `I` is an open subgroup that fixes
the generators and so acts trivially on the whole sheaf. This is the condition of
`IsVanishingInertiaTrivial`.

In SGA 7 the cone `RΦ` is functorial and carries its action. The vanishing cycles here are a
chosen cone. A map `L(s_σ)^* Φ(B) ⟶ Φ(B)` that is compatible with the triangle, the third
component of a morphism of triangles with given first two components, exists by the axioms of a
triangulated category but is not unique, and different choices can give different actions on
`Φ(B)`. On the cohomology sheaf of a fixed degree `n` the difference can be described. Write `u`
for the first map `Li^* K ⟶ Ψ(K)` of a vanishing-cycles triangle; then `Hⁿ(Φ)` is an extension
of `ker Hⁿ⁺¹(u)` by `coker Hⁿ(u)`. Two third components with the same first two components
differ on `Hⁿ` by a map that vanishes on the subsheaf `coker Hⁿ(u)` of the source and has image
in the subsheaf `coker Hⁿ(u)` of the target, so by a map from `ker Hⁿ⁺¹(u)` of the source
triangle to `coker Hⁿ(u)` of the target triangle. Such maps may be nonzero, and the triangle
axioms do not determine them. The continuity of the inertia action on `Hⁿ(Φ(B))` is therefore a
property of a family of maps and not of the chosen cone alone.
`StrictChartVanishingMapsInertiaStatement` asks for one family with the inertia condition, and
does not assert it of every family.

### The reduction

`FiniteNearbyVanishingStalkActionReductionStatement` is derived content. It isolates the two
inputs of `FiniteNearbyVanishingStalkActionStatement` that are large theorems, the finiteness
of `Ψ` and the continuity of the inertia action on `Φ`, from the rest of the argument. That
argument is the following.

1. *The nearby stalks.* The first part of `FiniteNearbyVanishingStalkActionStatement` is
   `FiniteNearbyStalkActionStatement` of
   `Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement`, which follows from
   `StrictChartNearbyConstructibleStatement` by `FiniteNearbyStalkActionReductionStatement` of
   the same module.
2. *A compatible system.* Take `S` from `StrictChartVanishingMapsInertiaStatement`. Replace its
   generic-fibre comparison `S.generic` by the third component of a morphism from the chosen
   vanishing triangle to the vanishing triangle of the model with an algebraically closed
   generic field (`algebraicChartVanishingTriangle`) whose first two components are the
   identity of `Li^* K` and the comparison `Ψ(K) ⟶ Ψ_a(K)`. This is how the Library theorem
   `vanishingCyclesTriangleReduction` obtains `S.IsSystem` from the three conditions of
   `VanishingCyclesMapsStatement`. The action `S.act` is unchanged, so the inertia condition
   still holds.
3. *Finiteness.* `Li^*` of the pullback of `B` to `X^nr` is bounded constructible, and so is
   `Ψ(B)` by `StrictChartNearbyConstructibleStatement`. The bounded constructible complexes
   with finite discrete coefficients form a triangulated subcategory, so the third vertex
   `Φ(B)` is bounded constructible. Its stalk cohomology at the lift `x` of a rational point,
   `pointStalkCohomology`, is then finite, as for `Ψ`.
4. *Laws.* `S.IsEquivariant` gives `IsVanishingCyclesAction Λ f B (S.act Λ B)`, whose second
   and third conjuncts are the unit and composition laws of the maps `L(s_σ)^* Φ(B) ⟶ Φ(B)`.
   They pass to the action `rationalPointStalkAction` of `G` on the stalk at `x`.
5. *Inertia.* Pullback to the point `x` is exact, so the open subgroup `U ∩ I` of
   `IsVanishingInertiaTrivial` acts trivially on the stalk cohomology `Hⁿ(Φ(B)_x)`.
6. *The whole group.* As for `Ψ`, `I` is a closed normal subgroup of `G` with procyclic
   quotient `G/I ≅ Gal(k̄/k)`, and for an action of `G` on a finite set in which an open
   subgroup of `I` acts trivially the kernel is open. This gives `IsDiscreteContinuousAction`, so the family of step 2 satisfies
   `IsFiniteVanishingStalkContinuous`.

The Lean statements do not depend on this argument.

## External declarations

The weil-conjectures commit is `a25955cde4f85f67bef3149a6efc3efe20c22132`. There `#print axioms`
reports `[propext, Classical.choice, Quot.sound]` for the four definitions of this module and
for every declaration named on this page, with these exceptions:

- the Library definition `IsDiscreteContinuousAction` reports `[propext, Quot.sound]`;
- the Mathlib declarations `eqToHom`, `CategoryTheory.Mod`, `IsUnit` and `Finite` depend on no
  axioms.

The definitions use the following declarations.

- From the Library: `endRing`, `endField`, `endGenericClosure`, `endStrictRing`,
  `endStrictRingHom` and `endUnramifiedField` (`Langlands.Correspondence.Laumon.Traits`);
  `strictRingGalois` and `strictRingGalois_comp_endStrictRingHom`
  (`Langlands.Correspondence.Laumon.StrictTargetTrait`); `strictChartSpecial` and
  `strictChartSpecialGalois` (`Langlands.Correspondence.Laumon.NearbyCycles`);
  `vanishingCycles`, `VanishingCyclesMaps`, `VanishingCyclesMaps.act`,
  `VanishingCyclesMaps.IsFunctorial`, `VanishingCyclesMaps.IsEquivariant` and
  `VanishingCyclesMaps.IsCoefficientCompatible`
  (`Langlands.Correspondence.Laumon.VanishingCycles`);
  `StrictChartNearbyConstructibleStatement`
  (`Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement`); and
  `FiniteNearbyVanishingStalkActionStatement`
  (`Langlands.Correspondence.Laumon.NearbyCycleContinuity`).
- From weil-conjectures, with module names given without their prefix `WeilConjectures`:
  `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarId`
  (`SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`),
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
  and auxiliary proof terms.
- From Mathlib: `IntermediateField.fixingSubgroup`, `eqToHom`,
  `DerivedCategory.homologyFunctor`, `AlgebraicGeometry.LocallyOfFiniteType`,
  `AlgebraicGeometry.QuasiCompact`, `AlgebraicGeometry.Spec`,
  `AlgebraicGeometry.Scheme.ProEt.topology`, `CategoryTheory.Sheaf`, `CategoryTheory.Mod`,
  `DerivedCategory`, `ringChar`, `IsUnit`, `Finite`, `DiscreteTopology`, `IsTopologicalRing` and
  the Krull topology `krullTopology` on `G`.

The rest of this page cites the following declarations. No declaration of this module uses
them.

- From the Library: `strictChartSpecialGalois_of_mem_fixingSubgroup`
  (`Langlands.Correspondence.Laumon.NearbyCyclesGaloisChart`); `chartVanishingTriangle`,
  `algebraicChartVanishingTriangle`, `IsVanishingCyclesAction` and `VanishingCyclesMaps.IsSystem`
  (`Langlands.Correspondence.Laumon.VanishingCycles`); `VanishingCyclesMapsStatement`
  (`Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement`);
  `vanishingCyclesTriangleReduction`
  (`Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction`);
  `FiniteNearbyStalkActionStatement` and `FiniteNearbyStalkActionReductionStatement`
  (`Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement`); and
  `pointStalkCohomology`, `rationalPointStalkAction`, `IsDiscreteContinuousAction` and
  `IsFiniteVanishingStalkContinuous` (`Langlands.Correspondence.Laumon.NearbyCycleContinuity`).
