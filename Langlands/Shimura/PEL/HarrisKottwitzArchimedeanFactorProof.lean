import Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactor
import Langlands.Shimura.PEL.HarrisKottwitzComponentCount
import Langlands.Shimura.PEL.HarrisIrreducibleCoefficientFinite
import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketCountProof

open NumberField Algebra

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Kottwitz's archimedean factor for the Harris signatures is `n`. -/
theorem harrisArchimedeanFactor : HarrisArchimedeanFactorStatement.{u,v,w,a,h} D C ρ := by
  intro hr hirr μ hμ χ m packet hχ hsep hmem hcover
  let : FiniteDimensional L W := harrisIrreducibleCoefficientFinite D ρ hirr
  rw [harrisKottwitzComponentCount D C hr, mul_one]
  exact harrisDiscreteSeriesPacketCount D C ρ hr hirr χ hχ μ hμ m packet hsep hmem hcover

end Langlands.Shimura.KottwitzReal
