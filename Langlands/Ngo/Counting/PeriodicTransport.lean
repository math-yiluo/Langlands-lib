import Langlands.Ngo.Counting.LoopNorm

/-! # Periodic transporters in the ambient loop group -/

namespace Langlands.Ngo.Counting

open Function GroupTheory

universe u v w

/-- An ambient transporter with Frobenius coboundary in a commutative subgroup
can be made periodic by right translation in the integral kernel exactly when
the projected twist class has finite order. -/
def PeriodicTransportStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (T : Type v) [CommGroup T] (ρ : T ≃* T)
    (i : T →* G), Injective i → (∀ a, i (ρ a) = σ (i a)) →
    ∀ (P : Type w) [CommGroup P] (s : P ≃* P) (φ : T →* P),
      Surjective φ → (∀ a, φ (ρ a) = s (φ a)) →
      (∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) →
      (∀ n : ℕ, 0 < n → ∀ k ∈ φ.ker, ∃ d ∈ φ.ker, k * ρ^[n] d = d) →
      ∀ (g : G) (z : T), g⁻¹ * σ g = i z →
        (IsOfFinOrder (twistClass s (φ z)) ↔
          ∃ d ∈ φ.ker, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt σ n (g * i d))

end Langlands.Ngo.Counting
