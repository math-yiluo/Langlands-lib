import Langlands.BushnellKutzko.SimpleCharacterClassCoverReduction
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterConjugationProof
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterLoweringReduction
import Langlands.BushnellKutzko.SimpleCharacterResidueComparisonReduction
import Langlands.BushnellKutzko.SimpleCharacterCriticalTranslationReduction
import Langlands.BushnellKutzko.SimpleCharacterTranslationReduction
import Langlands.BushnellKutzko.NonsplitFundamentalSimpleProof
import Langlands.BushnellKutzko.SimpleCharacterCommonCore
import Langlands.BushnellKutzko.SimpleStratumLatticePropertiesProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.IntertwinedUnitCharacter

namespace Langlands.BushnellKutzko

universe uF uV

/-- The fixed-depth simple-character class cover of BK94 (2.3). -/
theorem simpleCharacterClassCover : SimpleCharacterClassCoverStatement.{uF, uV} := by
  have hDet : SimpleCharacterCentralizerDeterminantStatement.{uF, uV} :=
    simpleCharacterCentralizerDeterminant_of_unitFiltration (by
      intro E _ _ _ _ V _ _ M m χ hIntertwining
      exact intertwinedUnitCharacter E V M (m + 1) (Nat.succ_pos m) χ
        (fun g => by simp only [hIntertwining, Set.mem_univ]))
  have hCoherence : SimpleCharacterCoherenceStatement.{uF, uV} :=
    simpleCharacterCoherenceFromRatios simpleStratumLatticeProperties simpleStratumGroupProperties
      simpleCharacterRestrictionTheorem simpleCharacterIntertwining hDet
      (simpleCharacterRatioIntertwining_of_covariance simpleCharacterCovariance)
  have hLowering : SimpleCharacterLoweringStatement.{uF, uV} :=
    simpleCharacterLoweringReduction simpleStratumGroupProperties
      simpleCharacterRestrictionTheorem simpleCharacterChoice simpleCharacterIntertwining
      simpleCharacterPairing hCoherence simpleCharacterCovariance pureStratumSimpleApproximation
  have hResidue : SimpleCharacterResidueComparisonStatement.{uF, uV} :=
    simpleCharacterResidueComparisonReduction pureStratumSimpleApproximation
      simpleCharacterRestrictionTheorem simpleCharacterIntertwining
  have hCritical : SimpleCharacterCriticalTranslationStatement.{uF, uV} :=
    simpleCharacterCriticalTranslationReduction hResidue hLowering nonsplitFundamentalSimple
  have hTranslation : SimpleCharacterTranslationStatement.{uF, uV} :=
    simpleCharacterTranslationReduction hCritical hLowering simpleCharacterRestrictionTheorem
      simpleCharacterChoice pureStratumSimpleApproximation
  exact simpleCharacterClassCoverReduction pureStratumSimpleApproximation simpleCharacterConjugation
    simpleCharacterChoice simpleCharacterRestrictionTheorem hCoherence hTranslation
    simpleCharacterCovariance

end Langlands.BushnellKutzko
