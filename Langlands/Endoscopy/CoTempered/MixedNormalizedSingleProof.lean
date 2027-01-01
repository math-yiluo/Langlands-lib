import Langlands.Endoscopy.CoTempered.MixedHatTraceProof
import Langlands.Endoscopy.CoTempered.MixedHatTraceReduction

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The normalized operators for a single mixed block in AGIKMS Proposition 4.5.2. -/
theorem mixedNormalizedSingle : MixedNormalizedSingleStatement.{u,t,l} :=
  mixedNormalizedSingleReduction.{u,t,l} mixedHatTrace.{u,t,l}

end Langlands.Endoscopy.CoTempered
