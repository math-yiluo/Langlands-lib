import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Shimura.PEL.HarrisNormOneRegularCharacterReduction

/-! # Regular characters of Harris discrete series -/

open Algebra NumberField

namespace Langlands.Shimura.KottwitzReal

universe u v w h

/-- Every Harris discrete series with central character `χ⁻¹` has a regular character
function representing its trace on the norm-one group. -/
theorem harrisNormOneDiscreteSeriesRegularCharacter
    {E : Type u} {F : Type v} {A : Type w}
    [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    HarrisNormOneDiscreteSeriesRegularCharacterStatement.{u,v,w,h} D C :=
  harrisNormOneRegularCharacterReduction D C
    Langlands.Archimedean.harishChandraRegularCharacter.{u,u,w,h}

end Langlands.Shimura.KottwitzReal
