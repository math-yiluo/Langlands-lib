import Langlands.Group.GL.Basic
import Mathlib.Tactic.FinCases

/-! # The determinant and the scalar matrix in rank one -/

namespace Langlands.RankinSelberg

open GeneralLinear

variable {F : Type*} [Field F]

/-- In rank one, a matrix is the scalar matrix of its determinant. -/
theorem scalar_determinant_rankOne (g : Langlands.GeneralLinear 1 F) :
    scalar (determinant g) = g := by
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.GeneralLinearGroup.coe_scalar]

end Langlands.RankinSelberg
