import Langlands.Endoscopy.Classification.TerminalLists
import Langlands.Endoscopy.CoTempered.LeviCutProof

/-! # Moving a retained plane into the list of GL factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open CoTempered
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

theorem no_repeated_of_zero (h : x.G.degree = 0) : ¬ B.RepeatedSelfDual x := by
  have he := blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P x).blocks ((B.degree x).trans h)
  rintro ⟨b,_,hc⟩
  simp [he] at hc

namespace Presentation
variable {q p : B.Presentation x}

/-- The GL list of `p` includes the pair that `q` retains in the split plane. -/
def AbsorbsPlane (p q : B.Presentation x) : Prop :=
  p.residual.G = Index.splitEven 0 ∧ ∃ b, B.PlanePair q.residual b ∧ p.glList = q.glList + {b}

theorem AbsorbsPlane.no_repeated (h : p.AbsorbsPlane q) : ¬ B.RepeatedSelfDual p.residual :=
  no_repeated_of_zero (by rw [h.1]; rfl)

private theorem ordered_labels (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (M : Multiset B.C.Block) (hm : (B.P x).blocks = M + M) :
    ∃ (n : ℕ) (f : Fin (n+1) → B.C.Block), B.C.dim (f 0) ≠ 1 ∧ Finset.univ.val.map f = M := by
  have ha : ¬ ∀ b ∈ M, B.C.dim b = 1 := by
    intro h
    apply ht
    apply hp.2.mpr
    intro b hb
    rw [hm,Multiset.mem_add,or_self] at hb
    have hd := h b hb
    exact Nat.eq_one_of_dvd_one ⟨B.C.lDim b,by rw [mul_comm]; exact hd.symm⟩
  push Not at ha
  obtain ⟨b,hb,hd⟩ := ha
  obtain ⟨L,hL⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨L.toList.length,(b :: L.toList).get,hd,?_⟩
  rw [Fin.univ_val_map,List.ofFn_get]
  change b ::ₘ (L.toList : Multiset B.C.Block) = M
  rw [Multiset.coe_toList,hL]

open private makeLevi castBlocks from Langlands.Endoscopy.CoTempered.LeviCutProof
open private plane_zero from Langlands.Endoscopy.Classification.TerminalLists

/-- The extra label need not be placed adjacent to the zero residual group. -/
theorem absorb_plane (H : StandardRange B) (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    {b : B.C.Block} (hb : B.PlanePair q.residual b) :
    ∃ p : B.Presentation x, 0 < p.t ∧ p.AbsorbsPlane q := by
  let M := q.glList + {b}
  have hm : (B.P x).blocks = M + M := by
    rw [q.blocks_twice,hb.2.2.2]
    unfold M
    ac_rfl
  have self (c : B.C.Block) (hc : c ∈ M) : B.C.dualConj c = c := by
    rcases Multiset.mem_add.mp hc with hc | hc
    · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hc
      exact q.selfDual j
    rw [Multiset.mem_singleton] at hc
    exact hc.symm ▸ hb.2.1
  have hdual : M.map B.C.dualConj = M :=
    (Multiset.map_congr (show M = M from rfl) (g := id) self).trans (Multiset.map_id _)
  have good : (B.P x).GoodAndPaired 0 := ⟨0,0,by simp,by simp⟩
  obtain ⟨y,hy,ey⟩ := realize_remainder H 0 M good (by rw [zero_add,hdual,hm])
  obtain ⟨n,f,hf,ef⟩ := ordered_labels hp ht M hm
  have sf (j : Fin (n+1)) : B.C.dualConj (f j) = f j :=
    self _ (ef ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
  obtain ⟨_,p,len,res,gl⟩ := makeLevi (x := x) (y := y) f hy.same
    (fun c => (H.sign x y hy c).symm) sf (fun _ => hf) (by rw [ey,zero_add,ef,hm])
  have e : p.glList = M := by
    unfold glList
    rw [castBlocks p.gl len,show (fun j => p.gl (Fin.cast len.symm j)) = f from funext gl,ef]
  exact ⟨p,by omega,plane_zero hb e,b,hb,e⟩

end Presentation
end Langlands.Endoscopy.Classification.PacketTable
