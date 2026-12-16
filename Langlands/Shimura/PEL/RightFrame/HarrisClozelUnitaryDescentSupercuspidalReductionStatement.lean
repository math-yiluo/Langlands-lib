import Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentSupercuspidalStatement
import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Reduction of stable unitary descent to spherical and real-place transfer -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra
open Langlands.Shimura.UnitaryFundamentalLemma Langlands.Shimura.ClozelRealPlace

/-- The spherical fundamental lemma and the real-place tests imply stable
unitary descent with supercuspidality at the divided place. -/
def ClozelUnitaryDescentSupercuspidalReductionStatement
  {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A] : Prop :=
  UnitarySphericalFundamentalLemma → HarrisClozelRealPlaceInputs →
    ClozelUnitaryDescentSupercuspidalStatement D C

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
