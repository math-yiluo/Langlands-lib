import Langlands.BushnellKutzko.NonsplitFundamentalSimpleProof
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.SimpleCharacterCriticalTranslationReduction
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterLoweringProof
import Langlands.BushnellKutzko.SimpleCharacterResidueComparisonReduction
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterTranslationReduction

/-! # The Translation Principle (BK94 (2.11)) -/

namespace Langlands.BushnellKutzko

universe uF uV

/-- The residue comparison of BK94 Lemma (5.2), with the equality
`𝔅₁ + 𝔓 = 𝔅₂ + 𝔓`, for simple strata with the same depth-zero character pairs. -/
theorem simpleCharacterResidueComparison :
    SimpleCharacterResidueComparisonStatement.{uF, uV} :=
  simpleCharacterResidueComparisonReduction pureStratumSimpleApproximation
    simpleCharacterRestrictionTheorem simpleCharacterIntertwining

/-- The critical case of the Translation Principle, the conclusion of
BK94 (5.3)–(5.6). -/
theorem simpleCharacterCriticalTranslation :
    SimpleCharacterCriticalTranslationStatement.{uF, uV} :=
  simpleCharacterCriticalTranslationReduction simpleCharacterResidueComparison
    simpleCharacterLowering nonsplitFundamentalSimple

/-- The Translation Principle of BK94 (2.11): equal sets of character pairs at
depth `m + 1` allow a simple lift of the first stratum at depth `m` to be matched
by a simple lift of the second with the same character pairs at depth `m`. -/
theorem simpleCharacterTranslation : SimpleCharacterTranslationStatement.{uF, uV} :=
  simpleCharacterTranslationReduction simpleCharacterCriticalTranslation
    simpleCharacterLowering simpleCharacterRestrictionTheorem simpleCharacterChoice
    pureStratumSimpleApproximation

end Langlands.BushnellKutzko
