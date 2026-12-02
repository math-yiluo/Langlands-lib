import Langlands.Galois.GaloisCoefficientExtensionProof
import Langlands.Galois.HarrisMiddleDegreeNormalizationReductionProof

/-!
# The arithmetic normalization of a middle-degree multiplicity space

`HarrisMiddleDegreeNormalizationStatement` follows from the extension of coefficients
`galoisCoefficientExtension` (at the universes `0, 0, 0, uA, uV`) and the reduction
`harrisMiddleDegreeNormalizationReduction`.
-/

universe uV uW uA

namespace Langlands.GaloisRepresentation

/-- **The arithmetic normalization of a middle-degree multiplicity space.** -/
theorem harrisMiddleDegreeNormalization :
    HarrisMiddleDegreeNormalizationStatement.{uV, uW, uA} :=
  harrisMiddleDegreeNormalizationReduction.{uV, uW, uA}
    galoisCoefficientExtension.{0, 0, 0, uA, uV}

end Langlands.GaloisRepresentation
