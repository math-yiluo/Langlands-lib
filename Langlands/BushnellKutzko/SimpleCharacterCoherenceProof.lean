import Langlands.BushnellKutzko.IntertwinedUnitCharacter
import Langlands.BushnellKutzko.SimpleCharacterCommonCore
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterRelativeDeterminant
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof

/-! # Coherence of simple character sets -/

namespace Langlands.BushnellKutzko

universe uF uV

private theorem centralizerDeterminant :
    SimpleCharacterCentralizerDeterminantStatement.{uF, uV} := by
  intro F _ _ _ _ V _ _ S q hS m η hη
  exact factorsThroughCentralizerDet_of_intertwined_simpleHGroup
    intertwinedUnitCharacter hS.1 q.tail η hη

/-- Equal simple-character domains with a common character have equal character sets. -/
theorem simpleCharacterCoherence : SimpleCharacterCoherenceStatement.{uF, uV} :=
  simpleCharacterCoherenceFromRatios simpleStratumLatticeProperties simpleStratumGroupProperties
    simpleCharacterRestrictionTheorem simpleCharacterIntertwining centralizerDeterminant
    (simpleCharacterRatioIntertwining_of_covariance simpleCharacterCovariance)

end Langlands.BushnellKutzko
