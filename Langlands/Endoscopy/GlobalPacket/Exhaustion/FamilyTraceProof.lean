import Langlands.Endoscopy.GlobalPacket.Exhaustion.FamilyTrace

/-! # Absolute summability of the packet traces over a compatible family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis.OperatorIdeals Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe k v p r g d w

private theorem trace_zero {H : Type} [Group H] [TopologicalSpace H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (T : TestAction.{w} M Q) :
    operatorTrace (T.act 0) = 0 := by
  have hz : T.act 0 = 0 := by
    ext v
    rw [T.integrated]
    simp
  rw [hz, operatorTrace_zero]

theorem familyTrace : FamilyTraceStatement.{k,v,p,r,g,d,w} := by
  intro F _ _ E _ _ _ C n X Φ Idx W _ _ L a B C' J ψ ht A O hb hO f Y hm
  let g := fun j => J.traced (Φ.t ψ) (Φ.c ψ) j Y
  have outer : HasSum (fun j : J.simple => g j.val) (Φ.form id A ψ f - J.corrections ψ ht Y) := by
    have hs : Function.support g ⊆ J.simple := by
      intro j hj
      by_contra hn
      exact hj (by simp [g, HeckeSystem.SimpleFamily.traced, hn])
    exact (hasSum_subtype_iff_of_support_subset hs).mpr (hb f Y hm)
  have inner (j : J.simple) : HasSum (fun i => FamilyTrace.term J O ψ Y ⟨j, i⟩) (g j.val) := by
    simp only [g, HeckeSystem.SimpleFamily.traced, dite_eq_left j.property]
    exact (((hO j).2.1 ψ (Y.val j.val)).1).mul_left (B.iota j.val)
  apply outer.sigma_of_hasSum inner
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg fun _ => norm_nonneg _]
  refine ⟨fun j => (inner j).summable.norm, ?_⟩
  apply summable_of_ne_finset_zero (s := (B.support J.datum J.ell J.σ Y).subtype (· ∈ J.simple))
  intro j hj
  have hy : Y.val j.val = 0 := by
    by_contra hn
    exact hj (Finset.mem_subtype.mpr ((Set.Finite.mem_toFinset _).mpr hn))
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
  intro i
  unfold FamilyTrace.term
  dsimp only
  rw [hy]
  exact (congrArg (fun z : ℂ => ‖B.iota j.val * z‖)
    (trace_zero ((O j ψ).rep i))).trans (by simp)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
