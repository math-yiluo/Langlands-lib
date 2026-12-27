import Langlands.Endoscopy.TransferFactor.WeilRelativeStepsReduction
import Langlands.Endoscopy.TransferFactor.WeilChiDataChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilTransportReduction
import Langlands.Endoscopy.TransferFactor.WeilChoiceCentralizerProof
import Langlands.Endoscopy.TransferFactor.WeilADataChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilADataChangeValueReduction
import Langlands.Endoscopy.TransferFactor.WeilCoherenceReductionProof
import Langlands.Endoscopy.TransferFactor.AlongTransportProof
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof
import Langlands.Endoscopy.TransferFactor.ChiChoiceChangeProof
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique
import Langlands.Endoscopy.Cover.PinnedDualGroupBraid
import Langlands.Endoscopy.TransferFactor.WeilSplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicCentralizerProof
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportReduction
import Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsFromPinnedProof
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.WeilTorusTransportProof
import Langlands.Endoscopy.TransferFactor.WeilDeltaIComparison
import Langlands.Endoscopy.TransferFactor.WeilDeltaIValueADataChangeProof
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicRootCorrespondence
import Langlands.Endoscopy.TransferFactor.WeilPinnedReductionProof
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealizationProof
import Langlands.Endoscopy.TransferFactor.WeilChoiceSplittingRealizationFromPinnedProof
import Langlands.Endoscopy.Cover.PinnedDualGroupSplittingConjugacy
import Langlands.Endoscopy.TransferFactor.WeilPinnedRootDatumProof
import Langlands.Endoscopy.Cover.PinnedDualGroupRepinProof
import Langlands.Endoscopy.Cover.PinnedDualGroupConjugationProof

/-! # Langlands–Shelstad, Theorem 3.7.A for quasi-split groups -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- For a strongly regular point the five-factor product is independent of the
admissible choices, with fixed Weil transfer data. -/
theorem deltaZeroIndependence : Weil.DeltaZeroIndependenceStatement.{u} :=
  have hI := Weil.deltaIChoiceValueEq.{u}
  have hPin := Weil.deltaIIITwoChoicePinnedFromRepin
    Cover.PinnedDualGroup.repin.{u, u, u} Weil.deltaIIITwoChoiceRootDatum
  have hReal := Weil.choiceSplittingRealizationFromPinned
    Cover.PinnedDualGroup.pinnedConjugation hPin
  have hCoh := Weil.deltaIIITwoChoiceCoherenceFromPinned ChiChoiceChange.chiChoiceChange
    Cover.PinnedDualGroup.simpleTitsExists
    Cover.PinnedDualGroup.simpleTitsUnique Cover.PinnedDualGroup.braid hPin
  have hTits := Weil.deltaIIITwoChoiceTitsFromPinned Cover.PinnedDualGroup.simpleTitsExists
    Cover.PinnedDualGroup.simpleTitsUnique Cover.PinnedDualGroup.braid hPin
  have hConj := Weil.splittingChangeConjugatorOfTransport
    (Weil.splittingChangeTransportReduction hTits Cover.PinnedDualGroup.splittingConjugacy
      Cover.PinnedDualGroup.simpleTitsExists hReal)
  have hValues := Weil.deltaIIITwoFromCoherence hCoh
  have hCls := hValues.1
  have hIII := hValues.2
  Weil.deltaZeroIndependenceReduction
    (Weil.deltaZeroTransportReduction Weil.choiceCentralizerLeTorus hI hIII
      Weil.endoscopicCentralizerLeTorus
      (Weil.deltaZeroTorusTransportReduction Weil.endoscopicRootCorrespondence)
      (Weil.deltaZeroAlongTransportReduction Weil.deltaIDeltaIIIOneTransport hCls))
    (Weil.deltaZeroSplittingChangeReduction hIII hCls hConj)
    (Weil.deltaZeroADataChangeReduction
      (Weil.deltaIADataChangeFromValue hI Weil.deltaIValueADataChange))
    (Weil.deltaZeroChiDataChangeReduction hIII hCls)

end Langlands.Endoscopy.TransferFactor.Weil
