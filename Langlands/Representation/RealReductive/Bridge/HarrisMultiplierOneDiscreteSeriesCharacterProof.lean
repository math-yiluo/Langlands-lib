import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterReduction
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacter
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacter

/-! # Harish-Chandra's discrete-series character formula on the multiplier-one Harris group

We prove `HarrisMultiplierOneDiscreteSeriesCharacterStatement` by applying
`harrisMultiplierOneDiscreteSeriesCharacterReduction` to Harish-Chandra's regularity
theorem on `H = ker ν` and his formula on the compact Cartan subgroup. -/

noncomputable section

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

/-- Harish-Chandra's discrete-series character formula on the multiplier-one Harris group
(Harish-Chandra 1966, §41, Theorem 16). -/
theorem harrisMultiplierOneDiscreteSeriesCharacter_holds :
    HarrisMultiplierOneDiscreteSeriesCharacterStatement.{u,v,w,h} D C :=
  harrisMultiplierOneDiscreteSeriesCharacterReduction D C
    (harrisMultiplierOneRegularCharacter D C) (harrisMultiplierOneCompactCartanCharacter D C)

end Langlands.RealReductive.Bridge
