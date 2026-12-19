import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # Transfer under central translation and equisingularity of finite support -/

open Filter Topology
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted

universe u v w t r s

/-- Transfer commutes with sufficiently small shifts on the full dual. For each
geometric distribution, small shifts in general position give equisingular support. -/
theorem shiftTransport : ShiftTransportStatement.{u,v,w,t,r,s} := by
  intro hD hC A B m T hT _ hdense he C Y _ _ p q d hq hd hm
    F _ _ _ _ _ I J _ _ S D a b σ χ hχ hrows hσ hindex
    K _ _ emb G _ _ M hM y z hw hrep
  refine ⟨fun c => ⟨rowsNear_of_invariants hm hd c,
    detects_of_invariants hD m hq he hdense c⟩, ?_, ?_⟩
  · filter_upwards [hrows, hχ.eventually_eq 1] with x hx hxχ
    rw [hxχ, map_one] at hx
    exact hx.dualMap hdense he hT
  · intro δ hδ
    let E := geometric B (fun c : {c // Equisingular M (y c)} => classFilter q c.val)
    refine Submodule.iSup_induction (fun c => geometricAt B (classFilter q c))
      (motive := fun τ => ∀ᶠ x in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α x ≠ 1) →
        (b (torusMap D x)).onDist τ ∈ E) hδ ?_ ?_ ?_
    · intro c τ hτ
      filter_upwards [hC F I K emb G M hM C S y z (fun x => σ (torusMap D x)) hw hrep c]
        with x hc hx
      apply Submodule.mem_iSup_of_mem (⟨σ (torusMap D x) c, hc hx⟩ : {c // Equisingular M (y c)})
      exact (b (torusMap D x)).onDist_local (hσ _) (hindex _) c hτ
    · refine Eventually.of_forall fun x _ => ?_
      rw [map_zero]
      exact E.zero_mem
    · intro τ υ hτ hυ
      filter_upwards [hτ, hυ] with x ht hu hx
      rw [map_add]
      exact E.add_mem (ht hx) (hu hx)

end Langlands.Endoscopy.Weighted
