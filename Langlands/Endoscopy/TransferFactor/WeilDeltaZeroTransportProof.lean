import Langlands.Endoscopy.TransferFactor.WeilTransportConditionalProof
import Langlands.Endoscopy.TransferFactor.WeilDeltaIComparison
import Langlands.Endoscopy.TransferFactor.WeilCoherenceReductionProof
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof
import Langlands.Endoscopy.TransferFactor.WeilPinnedReductionProof
import Langlands.Endoscopy.TransferFactor.ChiChoiceChangeProof
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique
import Langlands.Endoscopy.Cover.PinnedDualGroupBraid
import Langlands.Endoscopy.Cover.PinnedDualGroupRepinProof
import Langlands.Endoscopy.TransferFactor.WeilPinnedRootDatumProof

/-!
# The transport step of Langlands–Shelstad Theorem 3.7.A, Weil-type group

Comparison of splitting factors and coherence of the χ-data embeddings supply
the three inputs to `Weil.deltaZeroTransportConditional`.
-/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The embedding data of a second admissible choice admit auxiliary choices
preserving the first choice's value of `Δ_0`. -/
theorem deltaZeroTransport : DeltaZeroTransportStatement.{u} :=
  have hPin := deltaIIITwoChoicePinnedFromRepin Cover.PinnedDualGroup.repin
    deltaIIITwoChoiceRootDatum
  have hCoh := deltaIIITwoChoiceCoherenceFromPinned ChiChoiceChange.chiChoiceChange
    Cover.PinnedDualGroup.simpleTitsExists Cover.PinnedDualGroup.simpleTitsUnique
    Cover.PinnedDualGroup.braid hPin
  have hIII := deltaIIITwoFromCoherence hCoh
  deltaZeroTransportConditional deltaIChoiceValueEq hIII.2 hIII.1

end Langlands.Endoscopy.TransferFactor.Weil
