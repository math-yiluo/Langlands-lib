import Langlands.Endoscopy.CoTempered.MixedPairArthurReduction
import Langlands.Endoscopy.CoTempered.MixedPairStringsProof

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- On a product of two Arthur rows the twisted normalized operator exists
and acts through the given isomorphism by Arthur's action on the product. -/
theorem mixedPairArthur : MixedPairArthurStatement.{u, t, l} :=
  mixedPairArthur_of_strings MixedOperators.mixedPairStrings

end Langlands.Endoscopy.CoTempered
