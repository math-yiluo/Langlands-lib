import Langlands.Shimura.PEL.HarrisNormOneTemperedCharacterGrowth
import Langlands.Shimura.PEL.HarrisNormOneWeightedWeylIntegrability

/-! # Absolute integrability of Harris discrete-series coefficients against tempered characters -/

open Algebra NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

theorem harrisNormOneCoefficientTemperedIntegrability :
    HarrisNormOneCoefficientTemperedIntegrabilityStatement.{u,v,w,h} D C :=
  harrisNormOneCoefficientIntegrabilityStrictReduction D C
    (harrisNormOneExcessWeightedWeylDiscriminantIntegrability D C)
    (harrisNormOneTemperedCharacterGrowth D C)

end Langlands.Shimura.KottwitzReal
