import Langlands.Endoscopy.CoTempered.MixedPairRenormalizationReduction
import Langlands.Endoscopy.CoTempered.MixedNormalizerRatioSignProof
import Langlands.Endoscopy.CoTempered.MixedPairFactorRatioProof

/-! # Changing the reference pair for the mixed twisted operator -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- Apply the factor comparison and the sign of its value in the operator reduction. -/
theorem mixedPairRenormalization :
    MixedPairRenormalizationStatement.{u,t,l} :=
  mixedPairRenormalizationReduction mixedPairFactorRatio mixedNormalizerRatioSign

end Langlands.Endoscopy.CoTempered
