import Langlands.Endoscopy.Archimedean.PaleyWienerEstimate

/-! # Division by hyperplane factors in the scalar Paley–Wiener space -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

universe u

/-- One entire function with the full Paley–Wiener estimates at radius `r`. -/
def IsSlice {n : ℕ} (r : ℝ) (f : Parameter n → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ N, SliceBound r N f

/-- A fixed-degree estimate for division by a product of affine linear
forms and existence of a quotient for simple hyperplane zeros. -/
def PaleyWienerDivisionStatement : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 ≤ r → ∀ {ι : Type u} (s : Finset ι)
    (L : ι → Parameter n →L[ℂ] ℂ), (∀ i ∈ s, L i ≠ 0) →
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (c : ι → ℂ) (d : ℝ≥0) (q : Parameter n → ℂ), Differentiable ℂ q →
        ∀ A : ℝ, (∀ z, weight r d N z * ‖(∏ i ∈ s, (L i z - c i)) * q z‖ ≤ A) →
        ∀ z, weight r d N z * ‖q z‖ ≤ C * A) ∧
    ((∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ v, L i v = 1 ∧ L j v = 0) →
      ∀ (c : ι → ℂ) (f : Parameter n → ℂ), IsSlice r f →
        (∀ i ∈ s, ∀ z, L i z = c i → f z = 0) →
        ∃ q : Parameter n → ℂ, IsSlice r q ∧
          ∀ z, (∏ i ∈ s, (L i z - c i)) * q z = f z)

end Langlands.Endoscopy.Archimedean.PW
