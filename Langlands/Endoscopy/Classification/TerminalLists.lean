import Langlands.Endoscopy.Classification.TerminalResidual
import Langlands.Endoscopy.Classification.SwapAlignment
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # The GL multiset at a terminal residual parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

open private class_eq from Langlands.Endoscopy.Classification.SwapAlignment

theorem key_eq_of_blocks (ss : SemisimpleParameters K) (pres : ∀ z, B.Presents z)
    (hg : x.G = y.G) (hb : (B.P x).blocks = (B.P y).blocks) : x = y := by
  obtain ⟨G,h,ψ⟩ := x
  obtain ⟨H,h',φ⟩ := y
  change G = H at hg
  subst H
  obtain ⟨ρ,he,hρ⟩ := (pres ⟨G,h,ψ⟩).1
  obtain ⟨τ,ht,hτ⟩ := (pres ⟨G,h,φ⟩).1
  apply congrArg (fun a : G.Param => Key.mk G h a)
  apply Subtype.ext
  rw [← he,← ht]
  apply class_eq (ss _ h ρ) (ss _ h τ)
  intro z
  rw [hρ,hτ,hb]

namespace Presentation
variable {p q : B.Presentation x} {M N : Multiset B.C.Block}

def glList (p : B.Presentation x) := Finset.univ.val.map p.gl

theorem blocks_twice (p : B.Presentation x) :
    (B.P x).blocks = (B.P p.residual).blocks + p.glList + p.glList := by
  rw [p.blocks,show B.C.dualConj ∘ p.gl = p.gl from funext p.selfDual]
  rfl

/-- Count the pair in a terminal split plane once in addition to the removed GL list. -/
def TerminalList (p : B.Presentation x) (M : Multiset B.C.Block) : Prop :=
  (¬ B.RepeatedSelfDual p.residual ∧ M = p.glList) ∨
    ∃ b, B.PlanePair p.residual b ∧ M = p.glList + {b}

theorem terminal_list (h : B.TerminalResidual p.residual) : ∃ M, p.TerminalList M := by
  rcases h with h | ⟨b,hb⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  exact ⟨_,.inr ⟨b,hb,rfl⟩⟩

theorem TerminalList.count (h : p.TerminalList M) (b : B.C.Block) :
    M.count b = if B.C.dualConj b = b then (B.P x).blocks.count b / 2 else 0 := by
  rw [p.blocks_twice,Multiset.count_add,Multiset.count_add]
  split
  · rename_i hb
    rcases h with ⟨hn,rfl⟩ | ⟨c,hc,rfl⟩
    · have lt : ¬ 2 ≤ (B.P p.residual).blocks.count b := fun e => hn ⟨b,hb,e⟩
      omega
    rw [hc.2.2.2,Multiset.count_add,Multiset.count_add]
    omega
  · rename_i hb
    have hz : b ∉ p.glList := by
      intro hmem
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hmem
      exact hb (p.selfDual j)
    apply Multiset.count_eq_zero_of_notMem
    rcases h with ⟨_,rfl⟩ | ⟨c,hc,rfl⟩
    · exact hz
    rw [Multiset.mem_add,Multiset.mem_singleton]
    exact fun e => hb ((e.resolve_left hz).symm ▸ hc.2.1)

theorem TerminalList.unique (h : p.TerminalList M) (k : q.TerminalList N) : M = N :=
  Multiset.ext.mpr fun b => (h.count b).trans (k.count b).symm

/-- Only the order of the GL list, the placement of slots or the models may differ. -/
def Reordered (p q : B.Presentation x) : Prop :=
  p.residual = q.residual ∧ ∃ e : Fin p.t ≃ Fin q.t, ∀ j, q.gl (e j) = p.gl j

/-- A split plane is retained at one end and its GL label occurs on the other list. -/
def PlaneChange (p q : B.Presentation x) : Prop :=
  ∃ b, B.PlanePair p.residual b ∧
    ((q.residual.G = Index.splitEven 0 ∧ q.glList = p.glList + {b}) ∨
      ∃ c, B.PlanePair q.residual c ∧ c ≠ b ∧ q.glList + {c} = p.glList + {b})

private theorem family_eq {Q : Type*} {G H J : Index Q} (h : G.SameFamily H)
    (k : G.SameFamily J) (d : H.degree = J.degree) : H = J := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily,Index.degree]

theorem reordered (ss : SemisimpleParameters K) (pres : ∀ z, B.Presents z)
    (h : p.glList = q.glList) : p.Reordered q := by
  refine ⟨?_,Langlands.Endoscopy.Parameter.exists_equiv_of_map_univ_eq p.gl q.gl h⟩
  have e := p.blocks_twice.symm.trans q.blocks_twice
  rw [h] at e
  have hb := add_right_cancel (add_right_cancel e)
  apply key_eq_of_blocks ss pres _ hb
  apply family_eq p.same q.same
  rw [← B.degree,← B.degree,hb]

private theorem plane_zero {b : B.C.Block} (hp : B.PlanePair p.residual b)
    (he : q.glList = p.glList + {b}) : q.residual.G = Index.splitEven 0 := by
  have e := q.blocks_twice.symm.trans p.blocks_twice
  rw [he,hp.2.2.2] at e
  have hz : (B.P q.residual).blocks = 0 := by
    apply add_right_cancel (b := p.glList + {b} + (p.glList + {b}))
    rw [← add_assoc,e,zero_add]
    ac_rfl
  have hq := q.same
  have hs := p.same
  rw [hp.1] at hs
  have hd : q.residual.G.degree = 0 := by rw [← B.degree,hz]; rfl
  have hf : x.G.SameFamily (Index.splitEven 0) := by
    revert hs
    cases x.G <;> exact id
  exact family_eq hq hf hd

theorem terminal_cases (ss : SemisimpleParameters K) (pres : ∀ z, B.Presents z)
    (hp : B.TerminalResidual p.residual) (hq : B.TerminalResidual q.residual) :
    p.Reordered q ∨ p.PlaneChange q ∨ q.PlaneChange p := by
  obtain ⟨M,hm⟩ := terminal_list hp
  obtain ⟨N,hn⟩ := terminal_list hq
  have e := hm.unique hn
  rcases hm with ⟨_,rfl⟩ | ⟨b,hb,rfl⟩ <;> rcases hn with ⟨_,rfl⟩ | ⟨c,hc,rfl⟩
  · exact .inl (reordered ss pres e)
  · exact .inr (.inr ⟨c,hc,.inl ⟨plane_zero hc e,e⟩⟩)
  · exact .inr (.inl ⟨b,hb,.inl ⟨plane_zero hb e.symm,e.symm⟩⟩)
  by_cases eq : c = b
  · subst c
    exact .inl (reordered ss pres (add_right_cancel e))
  exact .inr (.inl ⟨b,hb,.inr ⟨c,hc,eq,e.symm⟩⟩)

end Presentation
end Langlands.Endoscopy.Classification.PacketTable
