import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! # Dual families for a graded bracket pairing -/

namespace Langlands.RealReductive

universe u

/-- Nondegeneracy in the positive argument gives ordered homogeneous
spanning vectors and partners dual within each degree. -/
def GradedBracketPartners : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (D : L) (f : L →ₗ[ℝ] ℝ),
    (∀ k : ℤ, 0 < k → ∀ X : L, ⁅D, X⁆ = (k : ℝ) • X → X ≠ 0 →
      ∃ Y : L, ⁅D, Y⁆ = ((1 - k : ℤ) : ℝ) • Y ∧ f ⁅X, Y⁆ ≠ 0) →
    ∃ (n : ℕ) (w : Fin n → ℤ) (X Y : Fin n → L),
      Monotone w ∧ (∀ i, 0 < w i) ∧
      (∀ i, ⁅D, X i⁆ = (w i : ℝ) • X i) ∧
      (∀ i, ⁅D, Y i⁆ = ((1 - w i : ℤ) : ℝ) • Y i) ∧
      (∀ k : ℤ, 0 < k → ∀ Z : L, ⁅D, Z⁆ = (k : ℝ) • Z →
        Z ∈ Submodule.span ℝ (X '' {i | w i = k})) ∧
      (∀ i j, w i = w j → f ⁅X i, Y j⁆ = if i = j then 1 else 0)

end Langlands.RealReductive
