import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Exterior actions from signed coefficient recursions -/

universe u v w z t

namespace Langlands.Algebra

/-- Anticommuting operators extend to an exterior action. If acting by a generator
inserts an index in the coefficients of a ring map up to sign, every such action
agrees with coefficient extraction up to signs and is free given a top unit. -/
def ExteriorActionStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (W : Type v) [AddCommGroup W] [Module F W]
    (I : Type z) [LinearOrder I] [Fintype I] (b : Module.Basis I F W)
    (R : Type w) [Ring R] [Algebra F R] (A : I → R →ₗ[F] R),
    (∀ i j x, A i (A j x) + A j (A i x) = 0) →
    (∃ φ : ExteriorAlgebra F W →ₐ[F] Module.End F R,
      ∀ i, φ (ExteriorAlgebra.ι F (b i)) = A i) ∧
    ∀ [Module (ExteriorAlgebra F W) R] [IsScalarTower F (ExteriorAlgebra F W) R]
      (S : Type t) [Ring S] [Algebra F S] (ρ q : R →ₐ[F] S)
      (κ : S ≃ₗ[F] (Finset I → R)) (c : Finset I → S),
      (∀ i x, ExteriorAlgebra.ι F (b i) • x = A i x) →
      c ∅ = 1 → (∀ z, z = ∑ s, c s * q (κ z s)) →
      (∀ x, κ (ρ x) ∅ = x) →
      (∀ (i : I) (s : Finset I), i ∉ s → ∃ u : ℤˣ,
        ∀ x, κ (ρ (A i x)) s = u • κ (ρ x) (insert i s)) →
      (∃ u : Finset I → ℤˣ, u ∅ = 1 ∧ ∀ s x, b.ExteriorAlgebra s • x = u s • κ (ρ x) s) ∧
      (Module.Finite F R → (∃ y, IsUnit (κ (ρ y) Finset.univ)) →
        Module.Free (ExteriorAlgebra F W) R)

end Langlands.Algebra
