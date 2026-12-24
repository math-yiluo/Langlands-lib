import Langlands.Endoscopy.TransferFactor.ADataChangeRoots
import Langlands.Endoscopy.TransferFactor.ADataChangeSplitting
import Langlands.Endoscopy.TransferFactor.ScRootPullbackProof
import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # Langlands–Shelstad, Lemmas 3.2.C and 3.2.D, for values of Δ_I -/

open Langlands.GroupScheme Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem deltaIValueADataChange : DeltaIValueADataChangeStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c A' _ hc hc' v hv
  obtain ⟨_, hgal, _, _, _, _, ⟨hG, hH, _⟩, _⟩ := hc.deltaIIITwo
  obtain ⟨v', hv'⟩ := hc'.deltaI
  refine ADataChange.value (a := choiceWithTorus a₀ c.inclusion c.isMaximal)
    (d := dsc) (A' := A') (v' := v') c.rootDatum scRootPullback hdata.reductive hc.rootDatum
    hgal ?_ hc.chiDatum hv hv'
  intro i
  exact (mem_endoscopic_roots_iff D hG hH hc.rootSubpairing hc.sT i).symm.trans
    (Set.ext_iff.mp hc.rootsH _)

end Langlands.Endoscopy.TransferFactor.Weil
