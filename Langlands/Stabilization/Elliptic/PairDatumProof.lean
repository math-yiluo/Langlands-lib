import Langlands.Stabilization.Elliptic.PairDatum
import Langlands.Stabilization.Elliptic.PairCocycleProof
import Langlands.Stabilization.Elliptic.PairExtensionProof

/-! # Construction of the elliptic Galois datum -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An open subgroup with trivial matrix lifts has trivial outer action.
This upgrades the closed extension to an elliptic Galois datum. -/
theorem pairDatum : PairDatumStatement := by
  intro F _ _ G L M a he hc κ
  obtain ⟨u, hu, hcoc, hf, hr⟩ := pairCocycle M a hc κ
  obtain ⟨E, hle, hclosed, hsemi, hker, ht, hal, ⟨U, hop, htr⟩, hconj, hell⟩ :=
    pairExtension M a he hc u hcoc
  let D : ExtensionDatum L := {
    group := E
    le := hle
    isClosed := hclosed.preimage continuous_subtype_val
    onto := fun σ => (hal σ).imp fun _ h => h.1
    s := M.embed a u
    s_mem := (M.isDual a).2.1 ⟨u, rfl⟩
    semisimple := hsemi
    dual_eq := hker
    outer_open := by
      refine ⟨U, hop, fun x hx hσ => ⟨x.1, ?_, fun y _ => rfl⟩⟩
      rcases x with ⟨g, σ⟩
      simpa [Prod.mk_mul_mk] using E.mul_mem hx (E.inv_mem (htr σ hσ))
    cocycle := PairLift.cocycle M a u
    isCocycle := hcoc
    conj := hconj }
  exact ⟨⟨D, hell, hf, hr⟩, u, hu, rfl, ht, hal⟩

end Langlands.Stabilization.Elliptic
