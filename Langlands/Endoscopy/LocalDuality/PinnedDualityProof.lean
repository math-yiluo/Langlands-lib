import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Endoscopy.LocalDuality.PinnedCentreProof
import Langlands.Endoscopy.LocalDuality.PinnedDualityReductionProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.Endoscopy.LocalDuality.TorusRestrictionTheorem

/-! # Local duality and maximal torus restriction for the pinned dual centre -/

namespace Langlands.Endoscopy.LocalDuality

/-- In the pinning at the given maximal torus, the fixed centre embeds continuously
into the fixed dual torus. On components the map corresponds to pullback of
characters along the induced map on local first cohomology. -/
theorem pinnedDuality : PinnedDualityStatement :=
  pinnedDualityReduction torusFundamental maximalTorusQuotient pinnedCentre torusRestriction

end Langlands.Endoscopy.LocalDuality
