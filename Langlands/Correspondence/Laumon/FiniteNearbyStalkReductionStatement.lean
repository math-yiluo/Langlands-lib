import Langlands.Correspondence.Laumon.NearbyCycleContinuity

/-!
# Finite nearby stalks from the finiteness of nearby cycles of strict charts

The first part of `FiniteNearbyVanishingStalkActionStatement`, about the nearby cycles `Ψ`, is
stated here on its own as `FiniteNearbyStalkActionStatement`. Its finiteness half rests on
Deligne's finiteness theorem for the nearby cycles of a strict chart at finite levels
(SGA 4½, *Th. finitude*, Théorème 3.2), stated here as `StrictChartNearbyConstructibleStatement`.
`FiniteNearbyStalkActionReductionStatement` is the implication from the latter to the former.
-/

universe u

open CategoryTheory AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- **Finiteness of the nearby cycles of a strict chart at finite levels** (SGA 4½,
*Th. finitude*, Théorème 3.2, p. 244): for a finite field `k` and a chart `f : X ⟶ Spec A` whose
strict chart `X^nr` is locally of finite type and quasi-compact over the strict target trait,
the nearby cycles `Ψ` of `traitNearbyModel ι f` carry bounded constructible complexes of sheaves
of `T`-modules on `X^nr` to bounded constructible complexes on the special fibre, for every
finite discrete ring `T` in which the characteristic of `k` is invertible. -/
def StrictChartNearbyConstructibleStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType (strictChartStructure ι f)]
    [QuasiCompact (strictChartStructure ι f)]
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T], IsUnit (ringChar k : T) →
      (traitNearbyModel ι f).PreservesBoundedConstructible (Profinite.continuousMapRingObj T)

/-- **Finite nearby stalks with a continuous action**, the first part of
`FiniteNearbyVanishingStalkActionStatement`: for a finite field `k`, a chart
`f : X ⟶ Spec (endRing k)` that is locally of finite type and quasi-compact, a finite discrete
ring `T` in which the characteristic of `k` is invertible, a bounded constructible complex `B`
of sheaves of `T`-modules on `X`, a rational point `x₀` of the special fibre and an integer `n`,
the stalk cohomology `Hⁿ(Ψ(B)_x)` at the lift `x` of `x₀` is finite and the orbit maps of the
arithmetic Galois group acting through `rationalNearbyStalkAction` are continuous for the
discrete topology. -/
def FiniteNearbyStalkActionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T], IsUnit (ringChar k : T) →
    ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T) X))),
      boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) B →
    ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
      (n : ℤ),
      Finite (nearbyStalkCohomology (Profinite.continuousMapRingObj T)
        (ι := endStrictRingHom k) f B (rationalStrictChartPoint (f := f) x₀ hx₀) n) ∧
      IsDiscreteContinuousAction (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ n).map
          (rationalNearbyStalkAction (Profinite.continuousMapRingObj T) B x₀ hx₀ σ))

/-- **The finite nearby stalks from the finiteness of nearby cycles**:
`StrictChartNearbyConstructibleStatement` implies `FiniteNearbyStalkActionStatement`, in the
same universe `u`. -/
def FiniteNearbyStalkActionReductionStatement : Prop :=
  StrictChartNearbyConstructibleStatement.{u} → FiniteNearbyStalkActionStatement.{u}

end Langlands.Henniart.Laumon
