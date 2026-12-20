import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Contractions and right coefficients in an exterior basis -/

universe u v w z t

namespace Langlands.Algebra

/-- A family of contractions relative to an exterior expansion anticommutes.
Contraction followed by coefficient extraction picks out the enlarged index
up to a sign, with positive sign for the empty starting index. -/
def ExteriorCoefficientStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (I : Type z) [LinearOrder I] [Fintype I] (b : Module.Basis I F V)
    (R : Type w) [Ring R] [Algebra F R] (S : Type t) [Ring S] [Algebra F S]
    (p : ExteriorAlgebra F V →ₐ[F] S) (q : R →ₐ[F] S)
    (κ : S ≃ₗ[F] (Finset I → R)) (D : I → S →ₗ[F] S),
    (∀ x, x = ∑ s, p (b.ExteriorAlgebra s) * q (κ x s)) →
    (∀ i y, D i (q y) = 0) →
    (∀ i j x, D i (p (ExteriorAlgebra.ι F (b j)) * x) +
      p (ExteriorAlgebra.ι F (b j)) * D i x = if i = j then x else 0) →
    (∀ i j x, D i (D j x) + D j (D i x) = 0) ∧
    (∀ i x, κ (D i x) ∅ = κ x {i}) ∧
    ∀ (i : I) (s : Finset I), i ∉ s → ∃ u : ℤˣ,
      ∀ x, κ (D i x) s = u • κ x (insert i s)

end Langlands.Algebra
