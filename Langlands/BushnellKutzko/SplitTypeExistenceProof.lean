import Langlands.BushnellKutzko.LevelZeroTypeContainmentProof
import Langlands.BushnellKutzko.PositiveLevelInitialStepProof
import Langlands.BushnellKutzko.ZeroDepthCharacterStepProof
import Langlands.BushnellKutzko.PositiveDepthCharacterStepProof

/-! # A representation containing no simple type contains a split type -/

namespace Langlands.BushnellKutzko

universe uF uπ uρ

/-- **BK93 (8.1.5).** An irreducible smooth representation of `GL_n(F)` with no simple
type contains a split type, for the same choice of additive character. -/
theorem splitTypeExistence : SplitTypeExistenceStatement.{uF, uπ, uρ} :=
  splitTypeExistenceReduction levelZeroTypeContainment positiveLevelInitialStep
    zeroDepthCharacterStep positiveDepthCharacterStep

end Langlands.BushnellKutzko
