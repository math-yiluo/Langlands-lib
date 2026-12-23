import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # `Δ_III₂` at admissible choices from the coherence of the χ-data embeddings, with a
Weil-type group

For the data of `Weil.IsQuasiSplitTransferData`, the coherence of the χ-data embeddings of
Langlands–Shelstad §2.6 on both sides (`Weil.DeltaIIITwoChoiceCoherenceStatement`) gives the
cocycle property and the class of the function `a` of LS §3.5
(`Weil.DeltaIIITwoChoiceCocycleClassStatement`) and the uniqueness of the value of `Δ_III₂`
(`Weil.DeltaIIITwoChoiceValueEqStatement`). The three statements are in the module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`.
-/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §2.6 and §3.5, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`:
if the χ-data embeddings are coherent on both sides at admissible choices, then the function `a`
of `Δ_III₂` is a cocycle with a well-defined class, and `deltaIIITwo` is the only value of
`Δ_III₂`. -/
def DeltaIIITwoFromCoherenceStatement : Prop :=
  Weil.DeltaIIITwoChoiceCoherenceStatement.{u} →
    Weil.DeltaIIITwoChoiceCocycleClassStatement.{u} ∧ Weil.DeltaIIITwoChoiceValueEqStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
