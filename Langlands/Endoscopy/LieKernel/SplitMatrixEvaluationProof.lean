import Langlands.Endoscopy.LieKernel.SplitMatrixEvaluation
import Langlands.Endoscopy.LieKernel.SplitMatrixValue

/-! # Evaluation on split regular pairs in the Lie algebra of GL₂ -/

namespace Langlands.Endoscopy.LieKernel

open SplitMatrix

universe u

/-- Regularity and the two Weyl phases for any normalized trace-pairing kernel. -/
theorem splitMatrixEvaluation : SplitMatrixEvaluationStatement.{u} := by
  intro F _ _ _ _ _ ψ G m diag tracePair a b hab
  exact ⟨regular_diag hab, weylOrder_diag hab, lieDiscriminantFactor_diag a b hab,
    fun P hP ht c d hcd => iHat_diag P hP ht hab hcd⟩

end Langlands.Endoscopy.LieKernel
