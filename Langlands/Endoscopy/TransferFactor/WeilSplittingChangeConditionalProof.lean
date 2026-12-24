import Langlands.Endoscopy.TransferFactor.WeilSplittingChangeConditional
import Langlands.Endoscopy.TransferFactor.WeilSplittingChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportReduction
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealizationProof
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits

/-! # The splitting step of LS Theorem 3.7.A from named inputs (proof)

Proof of `Weil.DeltaZeroSplittingChangeConditionalStatement` by composing three reductions:
`Weil.splittingChangeTransportReduction` (with `Cover.PinnedDualGroup.simpleTitsExists` for its
simple Tits input), `Weil.splittingChangeConjugatorOfTransport` and
`Weil.deltaZeroSplittingChangeReduction`.
-/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad Theorem 3.7.A, splitting step, from the named inputs of
`Weil.DeltaZeroSplittingChangeConditionalStatement`. -/
theorem deltaZeroSplittingChangeConditional :
    DeltaZeroSplittingChangeConditionalStatement.{u} :=
  fun hval hcls htits hconj hreal =>
    deltaZeroSplittingChangeReduction hval hcls
      (splittingChangeConjugatorOfTransport
        (splittingChangeTransportReduction htits hconj
          Cover.PinnedDualGroup.simpleTitsExists hreal))

end Langlands.Endoscopy.TransferFactor.Weil
