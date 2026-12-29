import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Algebra.HarishChandra.SplitCartanReductive
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # Finitely many central operators control Harish-Chandra parameters -/

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Uniform control by a finite set in the enveloping center, independent of
the parameter, chamber and central character. -/
def CentralSizeStatement : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L), IsSplitCartan H →
    ∀ q : Seminorm ℂ (H →ₗ[ℂ] ℂ),
      let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)
      ∃ (s : Finset Z) (C : ℝ), 0 < C ∧
        ∀ (Λ : H →ₗ[ℂ] ℂ) (χ : Z →ₐ[ℂ] ℂ), IsHarishChandraParameter H Λ χ →
          ∃ z ∈ s, 1 + q Λ ≤ C * ‖χ z‖

end Langlands.Stabilization.Local.WeightedReal
