import Langlands.Global.Factors.HeckeCompletedLFunctionExistenceStatement
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Proof of the existence of completed Hecke L-functions

`heckeCompletedLFunctionExistence_proof` proves `HeckeCompletedLFunctionExistenceStatement`: the
completed L-function of a Hecke character `χ` is the function `Λ` produced by Hecke's global
functional equation `heckeGlobalFunctionalEquation_proof`, applied to the standard additive
character of the adeles and to archimedean presentations of `χ` and `χ⁻¹`.
-/

noncomputable section

namespace Langlands.Global

universe u

/-- Every Hecke character of a number field has a completed L-function. -/
theorem heckeCompletedLFunctionExistence_proof :
    HeckeCompletedLFunctionExistenceStatement.{u} := by
  intro K _ _ χ
  exact χ.exists_isCompletedLFunction

end Langlands.Global
