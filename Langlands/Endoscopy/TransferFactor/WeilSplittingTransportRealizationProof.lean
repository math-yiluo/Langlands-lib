import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealization
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportInputs

/-! # Transports of pinnings from pinned dual groups (proof)

Proof of `Weil.SplittingChangeTransportReductionStatement` by
`Weil.exists_twistData_pinningTransport`.
-/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- `Weil.SplittingChangeTransportReductionStatement`: the four inputs give
`Weil.SplittingChangeTransportStatement`. -/
theorem splittingChangeTransportReduction :
    SplittingChangeTransportReductionStatement.{u} := by
  intro hT hS hE hR F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH hD γH γG c sT base baseH dualTorus rootHom rootHomH hreg hc hc'
  exact exists_twistData_pinningTransport hT hS hE hR hD hreg hc hc'

end Langlands.Endoscopy.TransferFactor.Weil
