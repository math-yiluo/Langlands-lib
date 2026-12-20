import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Exterior algebra from a coproduct in low degrees -/

open scoped TensorProduct

universe u v w z

namespace Langlands.Algebra

/-- Primitive generators, the signed interchange and a nonzero top power of a
quadratic class detect an exterior algebra. Only the indicated low-degree
projections and one counit identity are required. -/
def ExteriorCoproductStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (V : Type v) [AddCommGroup V] [Module F V]
    [Module.Finite F V] (A : Type w) [Ring A] [Algebra F A] [Module.Finite F A]
    (S : Type z) [Ring S] [Algebra F S]
    (p q Δ : A →ₐ[F] S) (κ : (A ⊗[F] A) ≃ₗ[F] S)
    (ε : A →ₐ[F] F) (e : S →ₗ[F] A)
    (f : ExteriorAlgebra F V →ₐ[F] A) (P : A →ₗ[F] V) (Q : A →ₗ[F] A)
    (L : A) (n : ℕ),
    let a := fun v => f (ExteriorAlgebra.ι F v)
    let B := Submodule.span F (Set.range fun u : V × V => a u.1 * a u.2)
    (∀ x y, κ (x ⊗ₜ[F] y) = p x * q y) →
    (∀ x y, e (p x * q y) = ε x • y) →
    (∀ x, e (Δ x) = x) →
    (∀ v, Δ (a v) = p (a v) + q (a v)) →
    (∀ v x, P (a v * x) = ε x • v) →
    (∀ v x, ∃ y, q (a v) * p x = p y * q (a v) ∧ P y = -P x) →
    (∀ x, Q (L * x) = ε x • L) →
    (∀ v x, Q (a v * x) ∈ B) →
    (∀ x, Commute (q L) (p x)) →
    Δ L - (p L + q L) ∈ Submodule.span F (Set.range fun u : V × V =>
      p (a u.1) * q (a u.2)) →
    L ^ n ≠ 0 → (∀ x, L ^ n * x = ε x • L ^ n) →
    L ∈ B ∧ Function.Bijective f

end Langlands.Algebra
