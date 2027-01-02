import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiating a family of linear forms in operator norm -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- Given the estimates through one extra order, the coefficients on a fixed
support and a fixed plane form a differentiable family in operator norm. -/
def TraceOperatorDerivativesStatement : Prop :=
  ∀ {B Y G : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) (v : Y → B →ₗ[ℝ] G) (C : ℕ → ℝ),
    (∀ j ≤ m + 1, 0 ≤ C j) → (∀ b, ContDiff ℝ (m+1 : ℕ) (fun y => v y b)) →
    (∀ j ≤ m + 1, ∀ y b, ‖iteratedFDeriv ℝ j (fun z => v z b) y‖ ≤ C j * ‖b‖) →
    ∃ V : Y → B →L[ℝ] G, (∀ y b, V y b = v y b) ∧ ContDiff ℝ m V ∧
      (∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ C j) ∧
      ∀ j ≤ m, ∀ y u b, iteratedFDeriv ℝ j V y u b =
        iteratedFDeriv ℝ j (fun z => v z b) y u

end Langlands.Stabilization.Local.Archimedean
