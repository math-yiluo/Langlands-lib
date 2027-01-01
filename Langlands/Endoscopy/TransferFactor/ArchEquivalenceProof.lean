import Langlands.Endoscopy.TransferFactor.ArchLSMultiplier
import Langlands.Endoscopy.TransferFactor.WeilLSDatum
import Langlands.Endoscopy.TransferFactor.WeilLSChoice

/-! # Direct equivalence for the archimedean transfer factors -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §4.4, allowing the multiplier of §1.2(iii). -/
theorem lsPointEquivalence : LSPointEquivalenceStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L D E q G H J _ _ _ _ _ _ a₀ _ _ dsc dG dH dJ ℓ m
    pair art jH jJ s₀ sH v x α hx ht hd
  obtain ⟨z, A, hg, hs, he⟩ := TransferFactor.Weil.LS.intermediate hx hd
  have hp := pointEquivalence F K W L A E q G H J a₀ dsc dG dH dJ ℓ m pair art jH jJ s₀ sH
    v x α he ht (TransferFactor.Weil.LS.transfer_data hg hd)
  constructor
  · intro h g c b hreg hc hb
    obtain ⟨t, hcoord⟩ := LS.exists_coordinates hd hc
    obtain ⟨hc', -, hval⟩ := LS.choice hg z hs v hc hcoord
    exact hval.symm.trans (hp.1 h g _ b hreg hc' hb)
  · intro G' _ ψ u u' hψ h h' g g' r s hreg hreg' hr hr'
    exact hp.2 G' ψ u u' hψ h h' g g' r s hreg hreg' (LS.inner hg z hs v hd hr) hr'

end Langlands.Endoscopy.TransferFactor.Arch.Weil
