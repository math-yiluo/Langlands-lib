import Langlands.Stabilization.Local.Archimedean.TraceOperatorDerivatives

/-! # Joint derivative estimates for variable auxiliary tests -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- A single term of (10) before multiplication by a central polynomial,
with simultaneous derivatives in both variables as needed for (11). -/
def JointTraceEvaluationStatement : Prop :=
  TraceOperatorDerivativesStatement →
  ∀ {B Y E G : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) (v : Y → B →ₗ[ℝ] G) (C : ℝ), 0 ≤ C →
    (∀ b, ContDiff ℝ (m+1 : ℕ) (fun y => v y b)) →
    (∀ j ≤ m + 1, ∀ y b, ‖iteratedFDeriv ℝ j (fun z => v z b) y‖ ≤ C * ‖b‖) →
    ∀ (f : E → B) (x : E) (A : ℝ), 0 ≤ A → ContDiffAt ℝ m f x →
    (∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A) →
    ∀ y, ContDiffAt ℝ m (fun p : E × Y => v p.2 (f p.1)) (x, y) ∧
    ∀ j ≤ m, (∀ u, iteratedFDeriv ℝ j (fun t => v y (f t)) x u =
      v y (iteratedFDeriv ℝ j f x u)) ∧
      ‖iteratedFDeriv ℝ j (fun p : E × Y => v p.2 (f p.1)) (x, y)‖ ≤ 2 ^ j * C * A

end Langlands.Stabilization.Local.Archimedean
