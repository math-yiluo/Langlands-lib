import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacter
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterReduction
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacterReduction
import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacter

/-! # The inverse discrete-series character sum on regular elliptic Harris stable classes

Harish-Chandra's regularity theorem and the compact Cartan formula on the
multiplier-one group give the character values used in the Weyl sum for the
full Harris group. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct
open Langlands.RealReductive.Bridge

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
  [FiniteDimensional L W]

/-- The sum of the packet member's character at the inverses of the ordinary
representatives equals the signed coefficient trace on the stable class. -/
theorem harrisRegularEllipticCharacterSum :
    HarrisRegularEllipticCharacterSumStatement.{u,v,w,a,h} D C ρ :=
  harrisRegularEllipticCharacterSum_of_general D C ρ
    (harrisMultiplierOneDiscreteSeriesCharacterReduction D C
      (harrisMultiplierOneRegularCharacterReduction D C
        Langlands.Archimedean.harishChandraRegularCharacter)
      (harrisMultiplierOneCompactCartanCharacter D C))

end Langlands.Shimura.KottwitzReal
