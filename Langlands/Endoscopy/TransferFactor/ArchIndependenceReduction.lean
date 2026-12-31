import Langlands.Endoscopy.TransferFactor.ArchSplittingComparison

/-! # Independence of the quasi-split transfer factor at infinity -/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- For a strongly regular point the five-factor product is independent of the
admissible choices, with fixed Weil transfer data. -/
theorem deltaZeroIndependenceOfDuality [Fact Arch.TorusDualityStatement.{u}] :
    Weil.DeltaZeroIndependenceStatement.{u} :=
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

/-- Langlands–Shelstad, Theorem 3.7.A and its quasi-split remark, at a real or complex place.
The rational splitting in the transfer data stays fixed. The maximal tori, auxiliary splittings,
admissible embedding, `a`-data and χ-data may vary. -/
theorem deltaZeroIndependence : DeltaZeroIndependenceStatement.{u} :=
  @deltaZeroIndependenceOfDuality.{u} ⟨Arch.torusDuality.{u}⟩

end Langlands.Endoscopy.TransferFactor.Arch.Weil
