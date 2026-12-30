import Langlands.Stabilization.Local.TwistedCuspidalSeparation
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # Testing separation on finite-dimensional spaces of cuspidal classes -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer
open Weighted Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

private theorem full_dual {W R : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (g : R → Module.Dual ℂ W) :
    Submodule.span ℂ (Set.range g) = ⊤ ↔ ∀ x, (∀ r, g r x = 0) → x = 0 := by
  let S := Submodule.span ℂ (Set.range g)
  have mem (x : W) : x ∈ S.dualCoannihilator ↔ ∀ r, g r x = 0 := by
    change x ∈ (S.dualCoannihilator : Set W) ↔ _
    rw [Submodule.coe_dualCoannihilator_span]
    simp
  change S = ⊤ ↔ _
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),
    Submodule.dualAnnihilator_eq_top_iff, eq_bot_iff, IsConcreteLE.le_iff]
  simp only [mem, Submodule.mem_bot]

set_option maxHeartbeats 1000000 in
/-- On compact cuspidal classes, separation is equivalent to spanning the dual on each
finite-dimensional subspace. Orbital detection and the induction reduction imply it. -/
theorem twistedCuspidalSeparation : TwistedCuspidalSeparationStatement := by
  intro F _ _ _ _ _ Y N B P O _ e _ E _ _ _ a Λ Rep tr R C _ _ cst j χ sep
  have hj (x : O.compact.Q) : j (e x) = O.ofCompact x := by
    change O.ofCompact (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hχ (ρ : Rep) (x : O.compact.Q) :
      χ ρ (e x) = tr ρ (O.ofCompact x) (point Λ 0) := by
    change tr ρ (j (e x)) (point Λ 0) = _
    rw [hj]
  constructor
  · constructor
    · intro hs W hfin hw
      apply (full_dual _).mpr
      intro x hx
      have h0 := hs (e.symm x.val) (hw x.val x.property) (fun ρ => hx ρ)
      apply Subtype.ext
      change x.val = 0
      apply e.symm.injective
      apply O.ofCompact_injective
      rw [h0, map_zero, map_zero]
    · intro hs x hc ht
      let W := Submodule.span ℂ ({e x} : Set Y.tests.Q)
      have hw : ∀ y ∈ W, ∀ r, cst r (j y) = 0 := by
        intro y hy r
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul, hj, map_smul, hc, smul_zero]
      let z : W := ⟨e x, Submodule.subset_span (Set.mem_singleton _)⟩
      have hz := (full_dual _).mp (hs W (by unfold W; infer_instance) hw) z
        (fun ρ => (hχ ρ x).trans (ht ρ))
      have hx : e x = 0 := congrArg Subtype.val hz
      rw [← hj, hx, map_zero]
  · intro V detect reduce x hc ht
    have hz : ∀ d ∈ V, d (e x) = 0 := by
      have h : Submodule.span ℂ (Set.range χ ∪ fromConstantTerms O e cst) ≤
          LinearMap.ker (Module.Dual.eval ℂ Y.tests.Q (e x)) := by
        apply Submodule.span_le.mpr
        rintro d (⟨ρ, rfl⟩ | ⟨r, u, rfl⟩)
        · exact (hχ ρ x).trans (ht ρ)
        · change u (cst r (j (e x))) = 0
          rw [hj, hc, map_zero]
      exact fun d hd => h (reduce hd)
    have hx : e x = 0 := by
      apply (orbitalQuotient Y.tests).2
      intro p
      rw [detect _ hz p, map_zero]
    rw [← hj, hx, map_zero]

end Langlands.Stabilization.Local.Twisted
