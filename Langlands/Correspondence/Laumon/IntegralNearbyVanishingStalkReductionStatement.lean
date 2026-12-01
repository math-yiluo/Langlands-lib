import Langlands.Correspondence.Laumon.NearbyCycleContinuity

/-!
# The integral stalks of the nearby and vanishing cycles from the finite levels

This module states that the integral clause of `AdicNearbyVanishingStalkStatement` follows from
the finite-level statement `FiniteNearbyVanishingStalkActionStatement`, as
`IntegralNearbyVanishingStalkReductionStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- **The integral stalks from the finite levels.** If the stalk cohomology of the nearby and
vanishing cycles at finite levels is finite (`FiniteNearbyVanishingStalkActionStatement`), then for
a finite field `k`, a chart `f : X ⟶ Spec (endRing k)` locally of finite type and quasi-compact, a
prime `ℓ` different from the characteristic of `k`, a rational point `x₀` of the special fibre, a
finite extension `L ⊆ ℚ̄_ℓ` of `ℚ_ℓ` and a derived complete bounded constructible complex `B` of
`𝒪_L`-module objects on `X`, every stalk cohomology module of `Ψ(B)` and of `Φ(B)` at the lift of
`x₀` is finitely generated over the global sections of `𝒪_L`. -/
def IntegralNearbyVanishingStalkReductionStatement : Prop :=
  FiniteNearbyVanishingStalkActionStatement.{u} →
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f] (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
    ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
      (L : PadicAlgCl.FiniteIntermediateField ℓ)
      (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X))),
      derivedCompleteIntegers ℓ L X B →
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) X) B →
      ∀ n : ℤ,
        Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ L.1))
          (nearbyStalkCohomology (Profinite.padicIntegersRingObj ℓ L.1)
            (ι := endStrictRingHom k) f B (rationalStrictChartPoint (f := f) x₀ hx₀) n) ∧
        Module.Finite (MonObj.Γ (Profinite.padicIntegersRingObj ℓ L.1))
          (pointStalkCohomology (Profinite.padicIntegersRingObj ℓ L.1) f
            (vanishingCycles (Profinite.padicIntegersRingObj ℓ L.1) (ι := endStrictRingHom k) f B)
            (rationalStrictChartPoint (f := f) x₀ hx₀) n)

end Langlands.Henniart.Laumon
