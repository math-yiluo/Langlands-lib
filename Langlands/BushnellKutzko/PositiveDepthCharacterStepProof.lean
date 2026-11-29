import Langlands.BushnellKutzko.CoarseChainCharacterProof
import Langlands.BushnellKutzko.PositiveDepthDerivedCharacterProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof

/-! # The positive-depth simple-character step of split-type existence -/

namespace Langlands.BushnellKutzko

universe uF uπ uρ

/-- The positive-depth case of BK93 (8.1.5). -/
theorem positiveDepthCharacterStep : PositiveDepthCharacterStepStatement.{uF, uπ, uρ} :=
  positiveDepthCharacterStepReduction simpleCharacterRestrictionTheorem
    positiveDepthCharacterPropagation_of_finiteIndex nonfundamentalDerivedCharacter
    nonsplitDerivedCharacter coarseChainCharacter

end Langlands.BushnellKutzko
