import Langlands.Endoscopy.TransferFactor.WeilTransportReduction
import Langlands.Endoscopy.TransferFactor.WeilChoiceCentralizerProof
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicCentralizerProof
import Langlands.Endoscopy.TransferFactor.WeilTorusTransportProof
import Langlands.Endoscopy.TransferFactor.AlongTransportProof
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicRootCorrespondence

/-!
# The transport step of Langlands–Shelstad Theorem 3.7.A, conditionally

`Weil.DeltaZeroTransportStatement` from the uniqueness statements for `Δ_I`, `Δ_III₂` and the
cocycle class of `Δ_III₂`, by composing the proved reductions and their inputs.
-/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad 1987, Theorem 3.7.A, transport step, from the uniqueness statements for
`Δ_I`, `Δ_III₂` and the cocycle class of `Δ_III₂`. -/
theorem deltaZeroTransportConditional : DeltaZeroTransportConditionalStatement.{u} :=
  fun hI hIII hcoc =>
    deltaZeroTransportReduction choiceCentralizerLeTorus hI hIII endoscopicCentralizerLeTorus
      (deltaZeroTorusTransportReduction endoscopicRootCorrespondence)
      (deltaZeroAlongTransportReduction deltaIDeltaIIIOneTransport hcoc)

end Langlands.Endoscopy.TransferFactor.Weil
