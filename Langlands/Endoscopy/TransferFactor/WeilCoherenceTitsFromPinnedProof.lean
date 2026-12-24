import Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsFromPinned
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof

/-! # Proof of the Tits facts at admissible choices from pinned dual groups

The proof of `Weil.DeltaIIITwoChoiceTitsFromPinnedStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsFromPinned`), from the general lemmas
`simpleLifts_of_pinnedDualGroup` and `isDualTitsRigid_of_simpleLifts` of the module
`Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §2.1, data of `Weil.IsQuasiSplitTransferData`: the Tits facts at
admissible choices on both sides. Reducedness and the pinned dual groups `Ĝ_c`, `Ĥ_c` come from
`DeltaIIITwoChoicePinnedStatement`; `DualTits.SimpleLifts` comes from them by
`simpleLifts_of_pinnedDualGroup`; rigidity is `isDualTitsRigid_of_simpleLifts`, with the
injectivity of `c.dualTorus` given by the dual splittings (`IsDualSplitting`) in the `Δ_III₂`
field of the choices. -/
theorem deltaIIITwoChoiceTitsFromPinned : DeltaIIITwoChoiceTitsFromPinnedStatement.{u} := by
  intro hE hU hB hPin F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair
    art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨⟨hRed, Ĝc, hjG, hxG⟩, hRedH, hH, Ĥc, hjH, hxH⟩ :=
    hPin F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hData γH γG c hreg hc
  obtain ⟨_, -, -, -, -, _, ⟨hS, hSH, -⟩, -⟩ := hc.deltaIIITwo
  have := hRed
  have := hRedH
  have hSL : DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom :=
    simpleLifts_of_pinnedDualGroup hE hU hB Ĝc hjG hxG
  have hSLH : DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH :=
    simpleLifts_of_pinnedDualGroup (L := ⟨L.n, D.group, hH⟩) hE hU hB Ĥc hjH hxH
  exact ⟨⟨hRed, hSL, isDualTitsRigid_of_simpleLifts hSL hS.injective⟩,
    hRedH, hSLH, isDualTitsRigid_of_simpleLifts hSLH hSH.injective⟩

end Langlands.Endoscopy.TransferFactor.Weil
