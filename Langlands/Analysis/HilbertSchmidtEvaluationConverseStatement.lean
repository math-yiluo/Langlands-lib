import Langlands.Analysis.HilbertSchmidtEvaluationStatement

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace Langlands.Analysis.OperatorIdeals

universe u v

/-- Every Hilbert–Schmidt map into complex L² has evaluations by continuous
linear functionals with integrably bounded squared norms. -/
def HilbertSchmidtEvaluationConverseStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (X : Type v) [MeasurableSpace X] (μ : Measure X) (A : E →L[ℂ] Lp ℂ 2 μ),
    IsHilbertSchmidt A → ∃ (k : X → E →L[ℂ] ℂ) (g : X → ℝ), Integrable g μ ∧
      (∀ z : E, (A z : X → ℂ) =ᵐ[μ] fun x => k x z) ∧
      (∀ᵐ x ∂μ, ‖k x‖ ^ 2 = g x)

end Langlands.Analysis.OperatorIdeals
