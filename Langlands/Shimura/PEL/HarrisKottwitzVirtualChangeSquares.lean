import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Mathlib.Algebra.Ring.SumsOfSquares

/-! # Signed sums of squares for a regular virtual change -/

noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A real-trivial virtual change is, up to a single sign, a sum of squares in the fixed field. -/
def HarrisKottwitzVirtualChangeSquaresStatement
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    (γ : D.rationalInvolution.similitudes) (hD : D.IsDivision) : Prop :=
  letI := D.similitudeSubfieldField γ hD
  letI := D.similitudeSubfieldBaseAlgebra γ
  IsRegularRational D γ → ∀ (b : VirtualChange (D := D) γ), b.Equivalent ℝ 1 →
    ∃ x : D.similitudeSubfieldFixed γ hD,
      (x.val = b.val.val ∨ x.val = -b.val.val) ∧ IsSumSq x

end Langlands.Shimura.PEL.KottwitzPointCount
