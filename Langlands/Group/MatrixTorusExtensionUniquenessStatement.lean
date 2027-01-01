import Langlands.Group.MatrixTorusExtensionStatement

/-! # Conjugacy of continuous extensions of a torus inclusion -/

open Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)

set_option autoImplicit false

namespace Langlands.Group.MatrixTorusExtension

open DiagonalTorusLie

/-- Two continuous injective homomorphisms with the
same prescribed restriction to the torus are conjugate in the target group. -/
def UniquenessStatement : Prop :=
  ∀ {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
    [Module.Finite ℤ Y] [Module.Free ℤ Y] [Module.Finite ℤ Y₁] [Module.Free ℤ Y₁]
    (H : Subgroup (ComplexGL n)) (H₁ : Subgroup (ComplexGL n₁))
    (j : Dual Y →* ComplexGL n) (j₁ : Dual Y₁ →* ComplexGL n₁),
    IsChart H j → IsChart H₁ j₁ → ∀ f : Y₁ →ₗ[ℤ] Y, Function.Surjective f →
    Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y} →
    (∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) →
    ∀ i k : H →* ComplexGL n₁,
      Continuous i → Function.Injective i → i.range ≤ H₁ →
      Continuous k → Function.Injective k → k.range ≤ H₁ →
      (∀ z (hz : j z ∈ H), i ⟨_, hz⟩ = j₁ (z.comp f.toAddMonoidHom.toMultiplicative)) →
      (∀ z (hz : j z ∈ H), k ⟨_, hz⟩ = j₁ (z.comp f.toAddMonoidHom.toMultiplicative)) →
      ∃ u ∈ H₁, ∀ x, i x = u * k x * u⁻¹

end Langlands.Group.MatrixTorusExtension
