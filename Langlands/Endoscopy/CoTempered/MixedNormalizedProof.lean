import Langlands.Endoscopy.CoTempered.MixedNormalizedReduction
import Langlands.Endoscopy.CoTempered.MixedHatTraceReduction
import Langlands.Endoscopy.CoTempered.MixedHatTraceProof
import Langlands.Endoscopy.CoTempered.MixedPairArthurProof
import Langlands.Endoscopy.CoTempered.MixedMiddleHolomorphyProof
import Langlands.Endoscopy.CoTempered.MixedMiddleStructureProof
import Langlands.Endoscopy.CoTempered.MixedPairRenormalizationProof

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The normalized intertwining families for a mixed block with a nonempty
complement, as in the proof of AGIKMS Proposition 4.5.2. -/
theorem mixedNormalized : MixedNormalizedStatement.{u,t,l} :=
  mixedNormalizedReduction.{u,t,l} mixedPairArthur mixedMiddleHolomorphy
    mixedMiddleStructure mixedPairRenormalization (mixedNormalizedSingleReduction mixedHatTrace)

end Langlands.Endoscopy.CoTempered
