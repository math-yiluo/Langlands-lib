import Langlands.Group.MatrixTorusExtensionStatement

/-! # Simultaneous conjugacy for pinned families through a central inclusion -/

open Langlands.Endoscopy.Parameter Multiplicative Topology
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)

set_option autoImplicit false

namespace Langlands.Group.MatrixTorusExtension

open DiagonalTorusLie

/-- A family of normalizers preserving a common torus, base and simple root maps.
The torus and lattice are part of the existential assertion. -/
def Pinned {n : ℕ} {I : Type} (H : Subgroup (ComplexGL n)) (s : I → ComplexGL n) : Prop :=
  (∀ σ, s σ ∈ Subgroup.normalizer (H : Set _)) ∧
  ∃ (X : Type) (_ : AddCommGroup X), Module.Finite ℤ X ∧ Module.Free ℤ X ∧
    ∃ (k : Dual X →* ComplexGL n) (Δ : Set X) (u : X → ℂ → ComplexGL n),
      IsChart H k ∧ LinearIndependent ℤ (fun x : Δ => (x : X)) ∧
      (∀ x, IsCurveRoot H k x → ∃ c : X →₀ ℕ, (c.support : Set _) ⊆ Δ ∧
        (x = c.sum (fun y m => m • y) ∨ -x = c.sum (fun y m => m • y))) ∧
      (∀ x ∈ Δ, IsCurveRoot H k x ∧ Function.Injective (u x) ∧
        (∀ r s, u x (r + s) = u x r * u x s) ∧ (∀ r, u x r ∈ H) ∧
        (∀ i j, ∃ p : Polynomial ℂ, ∀ r, (u x r).val i j = p.eval r) ∧
        ∀ z r, k z * u x r * (k z)⁻¹ = u x ((z (ofAdd x) : ℂ) * r)) ∧
      ∀ σ, ∃ d : X ≃+ X, d '' Δ = Δ ∧
        (∀ z, s σ * k z * (s σ)⁻¹ = k (z.comp d.symm.toAddMonoidHom.toMultiplicative)) ∧
        ∀ x ∈ Δ, ∀ r, s σ * u x r * (s σ)⁻¹ = u (d x) r

/-- The extension can be chosen so that for any two pinned families whose actions
agree up to individual inner twists, one conjugation of the second family suffices. -/
def PinnedExtensionStatement : Prop :=
  ∀ {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
    [Module.Finite ℤ Y] [Module.Free ℤ Y] [Module.Finite ℤ Y₁] [Module.Free ℤ Y₁]
    (H : Subgroup (ComplexGL n)) (H₁ : Subgroup (ComplexGL n₁))
    (j : Dual Y →* ComplexGL n) (j₁ : Dual Y₁ →* ComplexGL n₁),
    IsChart H j → IsChart H₁ j₁ → ∀ f : Y₁ →ₗ[ℤ] Y, Function.Surjective f →
    Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y} →
    (∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) →
    ∃ i : H →* ComplexGL n₁, IsClosedEmbedding i ∧ i.range ≤ H₁ ∧
      (∀ z (hz : j z ∈ H), i ⟨_, hz⟩ = j₁ (z.comp f.toAddMonoidHom.toMultiplicative)) ∧
      (∀ y ∈ H₁, ∃ (c : ↥(H₁ ⊓ Subgroup.centralizer (H₁ : Set _))) (h : H), y = c.val * i h) ∧
      (∀ (g : ComplexGL n) (g₁ : ComplexGL n₁),
        g ∈ Subgroup.normalizer (H : Set _) →
        g ∈ Subgroup.normalizer (j.range : Set _) →
        g₁ ∈ Subgroup.normalizer (H₁ : Set _) →
        g₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
        Compatible j j₁ f g g₁ →
        ∃ t : H, ∀ h h' : H, g * h.val * g⁻¹ = h'.val →
          g₁ * i h * g₁⁻¹ = i (t * h' * t⁻¹)) ∧
      ∀ {I : Type} (s : I → ComplexGL n) (t : I → ComplexGL n₁), Pinned H s → Pinned H₁ t →
        (∀ σ, ∃ v : H, ∀ x y : H, s σ * x.val * (s σ)⁻¹ = y.val →
          t σ * i x * (t σ)⁻¹ = i (v * y * v⁻¹)) →
        ∃ u ∈ H₁, ∀ σ (x y : H), s σ * x.val * (s σ)⁻¹ = y.val →
          u * t σ * u⁻¹ * i x * (u * t σ * u⁻¹)⁻¹ = i y

end Langlands.Group.MatrixTorusExtension
