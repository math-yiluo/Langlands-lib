import Langlands.Geometry.Perverse.MiddleAmplitude

/-! # Splitting a complex into its middle perverse cohomology objects -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- The summand in degree `i`, shifted back from the heart. -/
def piece (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) (K : Db ℓ X) (i : ℤ) : Db ℓ X :=
  ((perverseCohomology ℓ X h i).obj K).obj⟦-i⟧

/-- In the triangle for the step from degree `i - 1` to `i`, the connecting
map vanishes. We compute the step in degree zero after shifting by `i`. -/
def VanishingSteps (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) (K : Db ℓ X) : Prop :=
  let t := middleTStructure ℓ X h
  ∀ i : ℤ, (t.truncGEδLE (-1) 0 (by decide)).app ((t.truncLE 0).obj (K⟦i⟧)) = 0

/-- Vanishing of the successive connecting maps suffices for a finite
biproduct decomposition over any interval of middle bounds. -/
def PerverseSplittingStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p],
    ∃ h : HasMiddleCut ℓ X 0, ∀ K : Db ℓ X, VanishingSteps ℓ X h K →
      ∀ a b : ℤ, ge ℓ X a K → le ℓ X b K →
        Nonempty (K ≅ ⨁ fun j : Set.Icc a b ↦ piece ℓ X h K j.val)

end Langlands.Geometry.Perverse
