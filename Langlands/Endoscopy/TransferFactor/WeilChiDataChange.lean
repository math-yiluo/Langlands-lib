import Langlands.Endoscopy.Cover.PinnedDualGroupBraid
import Langlands.Endoscopy.Cover.PinnedDualGroupRepinProof
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique
import Langlands.Endoscopy.TransferFactor.ChiChoiceChangeProof
import Langlands.Endoscopy.TransferFactor.WeilChiDataChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof
import Langlands.Endoscopy.TransferFactor.WeilCoherenceReductionProof
import Langlands.Endoscopy.TransferFactor.WeilPinnedReductionProof
import Langlands.Endoscopy.TransferFactor.WeilPinnedRootDatumProof

/-! # Independence of the quasi-split transfer factor Δ₀ under a change of χ-data -/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad, Theorem 3.7.A, χ-data step. For admissible choices differing only
in the χ-data and their Weil forms, the changes in `Δ_II` and `Δ_III₂` cancel. -/
theorem deltaZeroChiDataChange : DeltaZeroChiDataChangeStatement.{u} :=
  have hPin := deltaIIITwoChoicePinnedFromRepin
    Cover.PinnedDualGroup.repin.{u, u, u} deltaIIITwoChoiceRootDatum
  have hCoh := deltaIIITwoChoiceCoherenceFromPinned ChiChoiceChange.chiChoiceChange
    Cover.PinnedDualGroup.simpleTitsExists
    Cover.PinnedDualGroup.simpleTitsUnique Cover.PinnedDualGroup.braid hPin
  have hValues := deltaIIITwoFromCoherence hCoh
  deltaZeroChiDataChangeReduction hValues.2 hValues.1

end Langlands.Endoscopy.TransferFactor.Weil
