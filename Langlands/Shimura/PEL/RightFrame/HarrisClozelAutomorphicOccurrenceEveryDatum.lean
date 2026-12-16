import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicOccurrenceReduction
import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalProof
import Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairProof
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualSplitCentreProof
import Langlands.Shimura.Unitary.SplitPlaceConjugatePair
import Langlands.Shimura.Unitary.QuasiSplitIsSplitAt
import Langlands.Shimura.Unitary.HarrisClozelRestrictedInvolutionStabilityProof
import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLProof

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- Clozel's transfer occurs as a cohomological automorphic finite part for every
datum and choice of signature charts satisfying the occurrence hypotheses. -/
theorem clozelAutomorphicOccurrenceEveryDatum :
    ClozelAutomorphicOccurrenceEveryDatumStatement := by
  intro E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _
  exact clozelAutomorphicOccurrenceReduction D C
    Langlands.Shimura.HarrisClozel.harrisClozelSupercuspidalGlobalJL
    Langlands.Shimura.HarrisClozel.harrisClozelRestrictedInvolutionStability
    Langlands.Global.Harris.conjugateSelfDualSquareIntegrablePair.{0, 0}
    Langlands.Global.Harris.conjugateSelfDualSplitCentre.{0}
    Langlands.Shimura.FiniteUnitary.splitPlaceConjugatePair.{0, 0}
    Langlands.Shimura.FiniteUnitary.quasiSplitIsSplitAt.{0, 0, 0}
    (clozelAutomorphicSimilitudeTransferSupercuspidal D C)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
