import Langlands.Stabilization.Descent.DescentDualNorms

/-! # Dual orbit norms of a realized row with full coverage -/

open CategoryTheory
namespace Langlands.Stabilization.Descent
open TwistedElliptic TwistedElliptic.EndoscopicTorus
open Global GeometricCoefficients StableParameters DescentGeometry
open Endoscopy.Nonstandard Nonstandard

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- If all absolute roots are active at the same point, their restrictions are of type 1. -/
private theorem only_type_one {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {T : EndoscopicTorus L} (d : T.Geom) {c : T.Target} (hall : ∀ a : T.OrbitRoot, a.active c) :
    ∀ a : T.OrbitRoot, ¬a.toRoot.Long ∧ ¬a.toRoot.Short := by
  have := d.reduced
  have hs : ∀ i : d.J, d.twist.S i ≠ 1 := by
    intro i hi
    have eq : (d.orbitOf i).normRoot = (d.orbitOf (d.twist.c i)).normRoot := by
      change (d.normsOf i).1 = (d.normsOf _).1
      apply T.norm_comp_injective
      dsimp only
      rw [d.norm_normsOf, d.norm_normsOf, d.twist.N_c i hi]
    have hl : (d.orbitOf (d.twist.c i)).toRoot.Long := by
      rw [d.long_iff, d.idx_orbitOf]
      exact ⟨i, hi, 0, by simp⟩
    have hn : ¬(d.orbitOf i).toRoot.Long := by
      rw [d.long_iff, d.idx_orbitOf]
      exact d.twist.not_long_of_S hi
    have ha := hall (d.orbitOf i)
    have hb := hall (d.orbitOf (d.twist.c i))
    unfold OrbitRoot.active at ha hb
    rw [ite_eq_right hn, eq] at ha
    rw [ite_eq_left hl, ha] at hb
    have bad : (-1 : AlgebraicClosure F) = 1 := congrArg Units.val hb.symm
    norm_num at bad
  intro a
  rw [d.long_iff, d.short_iff]
  exact ⟨fun ⟨b, hb, _⟩ => hs b hb, hs _⟩

/-- Apply activity and the dual equation of the realized first subsystem to each lift. -/
theorem descentDualNorms : DescentDualNormsStatement := by
  intro F _ _ V A P p G B T W hr hfull
  have hall (a : W.frame.T.OrbitRoot) := (hr.left_iff a).mpr (hfull a)
  have ht := only_type_one W.geom (c := W.pair.mu) (fun a => (hall a).1)
  refine ⟨ht, fun a => ?_⟩
  have h : W.dualValue a ^ a.toRoot.scale = 1 := (hall a).2
  rw [Root.scale, ite_eq_right (ht a).2, pow_one] at h
  exact h

end Langlands.Stabilization.Descent
