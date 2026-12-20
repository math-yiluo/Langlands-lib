import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Dual exterior bases for a top-degree trace -/

universe u v w z

namespace Langlands.Algebra

/-- The left trace dual to the monomial basis is homogeneous in complementary
lengths. Its singleton entries form a basis one degree below the top. -/
def ExteriorTraceStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (I : Type w) [LinearOrder I] [Fintype I] (b : Module.Basis I F V)
    (A : Type z) [Ring A] [Algebra F A] (H : ℤ → Submodule F A) [GradedAlgebra H]
    (e : ExteriorAlgebra F V ≃ₐ[F] A) (tr : A →ₗ[F] F),
    let B := b.ExteriorAlgebra.map e.toLinearEquiv
    let n : ℤ := Fintype.card I
    (∀ s : Finset I, B s ∈ H (s.card : ℤ)) →
    (∀ i : ℤ, i ≠ n → ∀ x ∈ H i, tr x = 0) → (∃ x, tr x ≠ 0) →
    tr (B Finset.univ) ≠ 0 ∧
    ∃ D : Module.Basis (Finset I) F A,
      (∀ s, D s ∈ H (n - s.card)) ∧
      (∀ s x, tr (D s * x) = B.repr x s) ∧
      ∃ d : Module.Basis I F (H (n - 1)), ∀ i, (d i : A) = D {i}

end Langlands.Algebra
