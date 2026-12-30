import Langlands.Endoscopy.CoTempered.MixedMiddleHolomorphyReductionProof
import Langlands.Endoscopy.CoTempered.CoTemperedHalfShiftProof
import Langlands.Endoscopy.CoTempered.MixedMiddleFactorsProof

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The reference-normalized twisted operator on the complementary row and the
split middle induction has an invertible value at the origin for every allowed
twisted automorphism of the middle induction. -/
theorem mixedMiddleHolomorphy : MixedMiddleHolomorphyStatement.{u,t,l} :=
  mixedMiddleHolomorphyReduction.{u,t,l} coTemperedHalfShift.{u,t,l} mixedMiddleFactors.{u,t,l}

end Langlands.Endoscopy.CoTempered
