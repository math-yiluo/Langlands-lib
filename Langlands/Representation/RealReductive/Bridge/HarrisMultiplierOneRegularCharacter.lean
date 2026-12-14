import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacterReduction

/-! # Harish-Chandra regularity for multiplier-one Harris summands -/

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open _root_.Algebra NumberField Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Every irreducible multiplier-one Harris summand has a regular character. -/
theorem harrisMultiplierOneRegularCharacter :
    HarrisMultiplierOneRegularCharacterStatement.{u,v,w,h} D C :=
  harrisMultiplierOneRegularCharacterReduction D C
    Langlands.Archimedean.harishChandraRegularCharacter

end Langlands.RealReductive.Bridge
