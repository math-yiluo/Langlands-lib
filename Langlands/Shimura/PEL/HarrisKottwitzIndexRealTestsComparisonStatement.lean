import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests
import Langlands.Shimura.PEL.HarrisKottwitzArchimedeanFactor

/-! # Comparison of the packet and index real tests -/

open Algebra NumberField

set_option autoImplicit false
set_option quotPrecheck false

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
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- A signed member function and the packet average, with the Harris archimedean factor,
supply the two real index tests. -/
def HarrisKottwitzIndexRealTestsComparisonStatement : Prop :=
  HarrisKottwitzRealTestsStatement.{u,v,w,a,h} D C ρ →
  HarrisArchimedeanFactorStatement.{u,v,w,a,h} D C ρ →
  HarrisKottwitzIndexRealTestsStatement.{u,v,w,a,h} D C ρ

end Langlands.Shimura.KottwitzReal
