import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow

/-! # Exterior presentation of a graded algebra with two counit identities -/

open scoped TensorProduct

universe u v w

namespace Langlands.Algebra

/-- A Künneth isomorphism, the two restrictions at the unit, graded symmetry
on the product and a nonzero top power suffice for the exterior presentation. -/
def GradedExteriorStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [Module.Finite F A]
    (S : Type w) [Ring S] [Algebra F S]
    (H : ℤ → Submodule F A) [GradedAlgebra H]
    (J : ℤ → Submodule F S) [GradedAlgebra J]
    (p q Δ : A →ₐ[F] S) (κ : (A ⊗[F] A) ≃ₗ[F] S)
    (ε : A →ₐ[F] F) (e r : S →ₗ[F] A) (L : A) (n : ℕ),
    (∀ i < 0, H i = ⊥) → (∀ i > 2 * (n : ℤ), H i = ⊥) →
    (∀ x, GradedAlgebra.proj H 0 x = algebraMap F A (ε x)) →
    (∀ i x, x ∈ H i → p x ∈ J i ∧ q x ∈ J i ∧ Δ x ∈ J i) →
    (∀ i j x y, x ∈ J i → y ∈ J j → x * y = (i * j).negOnePow • (y * x)) →
    (∀ x y, κ (x ⊗ₜ[F] y) = p x * q y) →
    (∀ x y, e (p x * q y) = ε x • y) → (∀ x y, r (p x * q y) = ε y • x) →
    (∀ x, e (Δ x) = x) → (∀ x, r (Δ x) = x) →
    L ∈ H 2 → L ^ n ≠ 0 →
    (∀ x ∈ H 1, Δ x = p x + q x) ∧ Module.finrank F (H 1) = 2 * n ∧
      ∃ f : ExteriorAlgebra F (H 1) ≃ₐ[F] A,
        ∀ v : H 1, f (ExteriorAlgebra.ι F v) = v.val

end Langlands.Algebra
