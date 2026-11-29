import Langlands.BushnellKutzko.IntertwinedUnitCharacter
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterCentralizerDeterminant
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.SimpleCharacterCommonCore
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterLoweringReduction
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof

/-! # Lowering the simple-character level (BK93 (3.5.9)) -/

namespace Langlands.BushnellKutzko

universe uF uV

private theorem coherenceFromRestriction
    (hRestriction : SimpleCharacterRestrictionStatement.{uF, uV}) :
    SimpleCharacterCoherenceStatement.{uF, uV} := by
  refine simpleCharacterCoherenceFromRatios simpleStratumLatticeProperties
    simpleStratumGroupProperties hRestriction simpleCharacterIntertwining ?_
    (simpleCharacterRatioIntertwining_of_covariance simpleCharacterCovariance)
  apply simpleCharacterCentralizerDeterminant_of_unitFiltration
  intro E _ _ _ _ V _ _ M m χ hχ
  exact intertwinedUnitCharacter E V M (m + 1) (Nat.succ_pos m) χ (fun g => by
    rw [hχ]
    exact Set.mem_univ g)

/-- Equality of the character-pair sets at a positive depth `m` gives equality of the
groups `H^m` and an equivalent first stratum with equal pairs at depth `m - 1`. -/
theorem simpleCharacterLowering : SimpleCharacterLoweringStatement.{uF, uV} :=
  simpleCharacterLoweringReduction simpleStratumGroupProperties simpleCharacterRestrictionTheorem
    simpleCharacterChoice simpleCharacterIntertwining simpleCharacterPairing
    (coherenceFromRestriction simpleCharacterRestrictionTheorem) simpleCharacterCovariance
    pureStratumSimpleApproximation

end Langlands.BushnellKutzko
