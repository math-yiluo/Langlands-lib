import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalStatement
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement
import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement
import Langlands.Shimura.Unitary.HarrisClozelRestrictedInvolutionStabilityStatement
import Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairStatement

/-! # Reduction of Clozel's transfer with the automorphic occurrence

The global Jacquet–Langlands transfer gives a summand with the constituent data
required by restricted involution stability and by the supercuspidal form of the
automorphic similitude transfer. See
`HarrisClozelAutomorphicOccurrenceReductionStatement.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality

variable {E F A : Type}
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
  [Module.Finite ℚ A]

/-- On the datum `D` and charts `C`, the two-place supercuspidal global transfer,
involution stability for a summand with complete constituent matching, the two
facts on conjugate self-dual cuspidal classes, the two local facts on the datum,
and the automorphic similitude transfer for a source with a supercuspidal component
at the divided place imply `ClozelAutomorphicOccurrenceStatement`. -/
def ClozelAutomorphicOccurrenceReductionStatement : Prop :=
  Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement →
  Langlands.Shimura.HarrisClozel.HarrisClozelRestrictedInvolutionStabilityStatement →
  Langlands.Global.Harris.ConjugateSelfDualSquareIntegrablePairStatement.{0, 0} →
  Langlands.Global.Harris.ConjugateSelfDualSplitCentreStatement.{0} →
  Langlands.Shimura.FiniteUnitary.SplitPlaceConjugatePairStatement.{0, 0} →
  Langlands.Shimura.FiniteUnitary.QuasiSplitIsSplitAtStatement.{0, 0, 0} →
  ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C →
  ClozelAutomorphicOccurrenceStatement D C

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
