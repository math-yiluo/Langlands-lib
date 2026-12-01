import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterTransferReduction
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SplitTypeJacquet.LevelZeroCase
import Langlands.BushnellKutzko.SplitTypeJacquet.PositiveCase
import Langlands.BushnellKutzko.ZeroSecondLevelSplitTypeJacquetStatement

/-! # Reduction of Jacquet nonvanishing for split types of level `(x, 0)` -/

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uπ uρ

/-- The beta-extension results used to obtain the exact zero-second-level
Jacquet nonvanishing statement. -/
def ZeroSecondLevelSplitTypeJacquetReductionStatement : Prop :=
  MaximalOrderBetaExtensionStatement.{uF, uF, 0} →
  BetaExtensionDeterminantComparisonStatement.{uF, 0, 0, uF} →
  NestedBetaExtensionInductionStatement.{uF, uF, 0, 0, 0} →
  NestedBetaExtensionTransferStatement.{uF, uF, 0, 0, 0, 0} →
  ZeroSecondLevelSplitTypeJacquetStatement.{uF, uπ, uρ}

/-- Apply the level-zero and positive-level arguments to the two forms of a
split type with zero second level. -/
theorem zeroSecondLevelSplitTypeJacquet_of :
    ZeroSecondLevelSplitTypeJacquetReductionStatement.{uF, uπ, uρ} := by
  intro hMax hCompare hNestedInd hNestedTransfer
  have hTransfer : SimpleCharacterTransferStatement.{uF, uF} :=
    simpleCharacterTransferReduction pureStratumSimpleApproximation simpleStratumGroupProperties
      simpleCharacterRestrictionTheorem simpleCharacterChoice
  have hHeis : HeisenbergRepresentationStatement.{uF, uF, 0, 0, 0} :=
    heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
      simpleStratumGroupProperties
  intro F _ _ _ _ n hn ψ _ π _ hπ K ρ hType hc
  rcases hType with hZero | ⟨x, hPos⟩
  · exact levelZeroSplitType_jacquet hn π hπ ρ hZero hc
  · exact positiveZeroSplitType_jacquet hTransfer hHeis hMax hCompare hNestedInd hNestedTransfer
      hn ψ π hπ ρ hPos hc

end Langlands.BushnellKutzko.SplitTypeJacquet
