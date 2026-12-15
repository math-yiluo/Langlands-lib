import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedProof
import Langlands.Representation.RealReductive.NondegenerateLimitTemperedReductionProof

namespace Langlands.RealReductive

universe u v w

/-- Every unitary nondegenerate limit of discrete series is tempered for every
Haar measure on the norm-one group. -/
theorem nondegenerateLimitTemperedProof :
    NondegenerateLimitTemperedStatement.{u, v, w} :=
  nondegenerateLimitTemperedReduction connectedNondegenerateLimitTempered

end Langlands.RealReductive
