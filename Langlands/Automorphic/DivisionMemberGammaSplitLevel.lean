import Langlands.Automorphic.DivisionMemberGammaSplitLevelReduction
import Langlands.Automorphic.SplitSimpleAlgebraGammaLevel

/-! # Uniform fixed vectors for automorphic summands at a split place -/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- Local gamma orders for the automorphic summands at a split finite place are bounded
below. A bound above gives one open subgroup fixing a nonzero vector in every summand
with a gamma factor of bounded order. -/
theorem divisionMemberGammaSplitLevel : DivisionMemberGammaSplitLevelStatement :=
  divisionMemberGammaSplitLevel_of_local splitSimpleAlgebraGammaLevel

end Langlands.Automorphic.DivisionHeckeClass
