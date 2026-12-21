import Mathlib.Analysis.Complex.Basic

/-! # Vanishing from a sum at three isomorphic places -/

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- The finite quotient step of the torus approximation argument. The three
copies of `T` have the same regular set, function and quotient map. `R` groups
the other places together. The sum is given only at regular points of `S`. -/
def ThreePlaceVanishingStatement : Prop :=
  ∀ (T : Type u) (R : Type v) (Q : Type w)
    [CommGroup T] [CommGroup R] [CommGroup Q]
    [TopologicalSpace T] [TopologicalSpace R] [TopologicalSpace Q]
    [Finite Q] [DiscreteTopology Q]
    (π : T →* Q) (ρ : R →* Q),
    Continuous π → Function.Surjective π → Continuous ρ →
    ∀ (A : Set T) (B : Set R),
    IsOpen A → Dense A → (∀ x ∈ A, x⁻¹ ∈ A) → IsOpen B → Dense B →
    ∀ (S : Set (T × T × T × R)),
    (∀ x y z r, π x * π y * π z * ρ r = 1 → (x, y, z, r) ∈ closure S) →
    ∀ (e : T → ℂ) (c : R → ℂ),
    ContinuousOn e A → ContinuousOn c B → (∀ x ∈ A, e x + e x⁻¹ = 0) →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ r ∈ B,
      (x, y, z, r) ∈ S → e x + e y + e z + c r = 0) →
    (∀ x ∈ A, e x = 0) ∧ (∀ r ∈ B, c r = 0)

end Langlands.Stabilization.Ordinary.Local
