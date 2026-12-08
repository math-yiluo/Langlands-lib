import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterStatement
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacterStatement
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterStatement

/-! # Reduction of the multiplier-one character formula to regularity and the compact Cartan
formula

Harish-Chandra's discrete-series character formula on the multiplier-one Harris group,
`HarrisMultiplierOneDiscreteSeriesCharacterStatement`, as a consequence of his regularity
theorem on that group (`HarrisMultiplierOneRegularCharacterStatement`) and of his formula on
the compact Cartan subgroup in his own normalization
(`HarrisMultiplierOneCompactCartanCharacterStatement`). -/

open Algebra NumberField

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Harish-Chandra's regularity theorem and his compact Cartan character formula on the
multiplier-one subgroup of a Harris similitude group imply the character formula of
`HarrisMultiplierOneDiscreteSeriesCharacterStatement`, in the normalization with a strictly
decreasing integral weight and the Weyl denominator. -/
def HarrisMultiplierOneDiscreteSeriesCharacterReductionStatement : Prop :=
  HarrisMultiplierOneRegularCharacterStatement.{u,v,w,h} D C →
    HarrisMultiplierOneCompactCartanCharacterStatement.{u,v,w,h} D C →
      HarrisMultiplierOneDiscreteSeriesCharacterStatement.{u,v,w,h} D C

end Langlands.RealReductive.Bridge
