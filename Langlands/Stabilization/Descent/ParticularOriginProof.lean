import Langlands.Stabilization.Descent.ParticularOrigin
import Langlands.Endoscopy.MW.CentralFibreProof
import Langlands.Endoscopy.MW.DualTwistProof

/-! # The pinned lift at a rational origin and its contravariant dual -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme Endoscopy Endoscopy.MW Endoscopy.LocalDuality
open Endoscopy.SimultaneousTransfer Multiplicative Ngo

attribute [local instance] Endoscopy.MW.geometricAffine

private theorem dual_lift (D : Nonstandard.BasedDatum.{0,0,0})
    (e : basedAutomorphisms D.datum D.base) :
    let P := splitPinning (dualDatum D) ℂ
    ∃ u : P.Iso P, u.groupIso = (dualPinnedAction D e⁻¹).asIso ∧
      u.indexEquiv = e.val.indexEquiv.symm := by
  let P := splitPinning (dualDatum D) ℂ
  let v := splitOuterEquiv (dualDatum D) ℂ (flipBased D.datum D.base e⁻¹)
  exact ⟨P.isoOfBasedRootDatumAut v, rfl, P.isoOfRootDatumEquiv_indexEquiv P v.val v.property⟩

/-- The corrected pinned arrow realizes the based twist, with the inverse
root permutation on the dual and forward cocharacters in torus evaluation. -/
theorem origin : OriginStatement := by
  intro F _ _ G _ _ d θ a b hs hfin hb
  have ha := pinnedTwist.changeOrigin d θ a
  have hl := CentralFibre.pinned_rigid d.toSplitPinning b
  rw [hb] at hl
  change b = d.toSplitPinning.isoOfBasedRootDatumAut (pinnedTwist d (adjointAt θ a)) at hl
  rw [ha] at hl
  let p := d.toSplitPinning
  let e := pinnedTwist d θ
  have hi : e.val.indexEquiv = b.indexEquiv := by
    rw [hl]
    exact (p.isoOfRootDatumEquiv_indexEquiv p e.val e.property).symm
  have hc (ν : cocharacterLattice p.torus) :
      e.val.coweightEquiv.symm ν = cocharacterLattice.congr b.torusIso ν := by
    rw [hl]
    exact (DFunLike.congr_fun (p.basedRootDatumAutTorusLift_cocharacter e) ν).symm
  obtain ⟨_, _, _, hchange, horder, htorus, _⟩ :=
    dualTwist_spec G d θ (MonoidHom.id (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  refine ⟨ha, hl.symm, hi, hc, fun τ => d.starAction_eq_galoisAction τ (hs.1 τ),
    hchange a, isOfFinOrder_iff_pow_eq_one.mpr (horder hfin), ?_, ?_⟩
  · rw [← hi]
    exact dual_lift (pinningDatum d) e
  · intro κ
    obtain ⟨κ', hκ, heval⟩ := htorus κ
    refine ⟨κ', hκ, fun ν => ?_⟩
    rw [← hc ν]
    exact heval ν

end Langlands.Stabilization.Descent.ParticularDual
