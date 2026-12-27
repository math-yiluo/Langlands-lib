import Langlands.Endoscopy.TransferFactor.WeilADataChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilADataChangeValueReduction
import Langlands.Endoscopy.TransferFactor.WeilDeltaIComparison
import Langlands.Endoscopy.TransferFactor.WeilDeltaIValueADataChangeProof

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The `a`-data step of Langlands–Shelstad, Theorem 3.7.A. Changing only the
`a`-data of an admissible choice preserves `Δ₀` if the new choice is admissible. -/
theorem deltaZeroADataChange : DeltaZeroADataChangeStatement.{u} :=
  deltaZeroADataChangeReduction
    (deltaIADataChangeFromValue deltaIChoiceValueEq deltaIValueADataChange)

end Langlands.Endoscopy.TransferFactor.Weil
