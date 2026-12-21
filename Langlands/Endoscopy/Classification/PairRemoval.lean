import Langlands.Endoscopy.Classification.ProperInduction

/-! # Removing one hyperbolic pair of blocks from a local parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open scoped Classical

universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- Conditions on the block realization. Deletion is only required for a
chosen bad half or a good type occurring together with its dual. -/
structure PairRemoval : Prop where
  dualDim : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b
  goodDual : ∀ b, B.C.goodType (B.P x).group b → B.C.dualConj b = b
  closed : ∀ (b : B.C.Block) (r : Multiset B.C.Block),
    (b ∈ (B.P x).bad ∨ B.C.goodType (B.P x).group b) →
    (B.P x).blocks = r + {b} + {B.C.dualConj b} →
    ∃ y : Key K, x.G.SameFamily y.G ∧ (B.P y).blocks = r ∧
      ∀ c, B.C.goodType (B.P y).group c ↔ B.C.goodType (B.P x).group c

namespace PairRemoval
variable {B x}

private theorem find_pair (h : B.PairRemoval x)
    (hnd : ¬ ((B.P x).bad = 0 ∧ Function.Injective (B.P x).block)) :
    ∃ b r, (b ∈ (B.P x).bad ∨ B.C.goodType (B.P x).group b) ∧
      (B.P x).blocks = r + {b} + {B.C.dualConj b} := by
  by_cases he : (B.P x).bad = 0
  · have hn : ¬ (Finset.univ.val.map (B.P x).block).Nodup :=
      fun hd => hnd ⟨he, Fintype.nodup_map_univ_iff_injective.mp hd⟩
    rw [Multiset.nodup_iff_count_le_one] at hn
    obtain ⟨b,hb⟩ := not_forall.mp hn
    have hc : 2 ≤ (Finset.univ.val.map (B.P x).block).count b := by omega
    have hm := Multiset.count_pos.mp (by omega :
      0 < (Finset.univ.val.map (B.P x).block).count b)
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hm
    have hg := (B.P x).good j
    have hle : ({(B.P x).block j} + {(B.P x).block j} : Multiset B.C.Block) ≤
        Finset.univ.val.map (B.P x).block := by
      simpa [Multiset.replicate_succ, Multiset.singleton_add] using
        Multiset.le_count_iff_replicate_le.mp hc
    obtain ⟨s,hs⟩ := exists_add_of_le hle
    refine ⟨_, s, .inr hg, ?_⟩
    rw [ECR.Parameter.blocks, ECR.Catalog.expand, he, h.goodDual _ hg, hs]
    simp only [Multiset.map_zero, zero_add, add_zero]
    ac_rfl
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero he
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨b, t + Finset.univ.val.map (B.P x).block + t.map B.C.dualConj, .inl hb, ?_⟩
  rw [ECR.Parameter.blocks, ECR.Catalog.expand, ht, Multiset.map_cons,
    ← Multiset.singleton_add, ← Multiset.singleton_add]
  ac_rfl

private theorem count_good (P : ECR.Parameter.{u,v,w,i} B.C) (c : B.C.Block) :
    Fintype.card {j // P.block j = c} =
      if B.C.goodType P.group c then P.blocks.count c else 0 := by
  split
  · rename_i hg
    have hl : c ∉ P.bad := fun h => (P.other c h).1 hg
    have hr : c ∉ P.bad.map B.C.dualConj := by
      intro hm
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hm
      exact (P.other b hb).2 hg
    rw [ECR.Parameter.blocks, ECR.Catalog.expand, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_zero_of_notMem hl, Multiset.count_eq_zero_of_notMem hr,
      zero_add, add_zero, Multiset.count_map, Fintype.card_subtype]
    simp only [Finset.card_def, Finset.filter_val, eq_comm (a := c)]
  · rename_i hg
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun j => hg (j.property ▸ P.good j.val)⟩

private abbrev Slots (x y : Key K) (b : B.C.Block) :=
  (B.P y).I ⊕ ({_j : Fin 1 // B.C.goodType (B.P x).group b} × Bool)

private theorem place_pair (h : B.PairRemoval x) (y : Key K) (b : B.C.Block)
    (hb : b ∈ (B.P x).bad ∨ B.C.goodType (B.P x).group b)
    (he : (B.P x).blocks = (B.P y).blocks + {b} + {B.C.dualConj b})
    (hg : ∀ c, B.C.goodType (B.P y).group c ↔ B.C.goodType (B.P x).group c) :
    ∃ e : Slots (B := B) x y b ≃ (B.P x).I,
      (∀ k, (B.P x).block (e (.inl k)) = (B.P y).block k) ∧
      ∀ j a, (B.P x).block (e (.inr (j,a))) = b := by
  let f : Slots (B := B) x y b → B.C.Block := Sum.elim (B.P y).block (fun _ => b)
  have hf (c) : Fintype.card {j // f j = c} = Fintype.card {j // (B.P x).block j = c} := by
    have hs {α : Type i} [Fintype α] (a : α → B.C.Block) :
        Fintype.card {j // a j = c} = ∑ j, if a j = c then 1 else 0 := by
      simp [Fintype.card_subtype]
    rw [hs, Fintype.sum_sum_type]
    change ((∑ j, if (B.P y).block j = c then 1 else 0) +
      ∑ _ : {_j : Fin 1 // B.C.goodType (B.P x).group b} × Bool,
        if b = c then 1 else 0) = _
    rw [← hs (B.P y).block, count_good, count_good]
    simp only [hg, he, Multiset.count_add, Multiset.count_singleton]
    rcases hb with hbad | hgood
    · obtain ⟨hl,hr⟩ := (B.P x).other b hbad
      by_cases hgc : B.C.goodType (B.P x).group c
      · have h₁ : c ≠ b := fun e => hl (e ▸ hgc)
        have h₂ : c ≠ B.C.dualConj b := fun e => hr (e ▸ hgc)
        simp [hgc,h₁,h₂,Ne.symm h₁]
      · simp [hl,hgc]
    · rw [h.goodDual b hgood]
      by_cases e : c = b
      · subst c
        simp [hgood,Fintype.card_subtype,add_assoc]
      · simp [e,Ne.symm e]
  let a := fun c => Fintype.equivOfCardEq (hf c)
  exact ⟨Equiv.ofFiberEquiv a, fun k => Equiv.ofFiberEquiv_map a (.inl k),
    fun j t => Equiv.ofFiberEquiv_map a (.inr (j,t))⟩

private theorem boundary (h : B.PairRemoval x) (hp : B.Presents x)
    (hn : ¬ x.G.Tempered x.ψ) (y : Key K) (b : B.C.Block)
    (he : (B.P x).blocks = (B.P y).blocks + {b} + {B.C.dualConj b})
    (hy : y.G = Index.splitEven 0) : B.C.dim b ≠ 1 := by
  intro hb
  apply hn
  apply hp.2.mpr
  have hy0 : (B.P y).blocks = 0 := by
    by_contra hn'
    obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero hn'
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hc
    have hd := B.degree y
    rw [hy, ECR.Catalog.dimension, hs, Multiset.map_cons, Multiset.sum_cons] at hd
    have hpos : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos c) (B.C.arthurPos c)
    change _ = 0 at hd
    omega
  intro c hc
  rw [he, hy0, zero_add, Multiset.mem_add, Multiset.mem_singleton,
    Multiset.mem_singleton] at hc
  have hc1 : B.C.dim c = 1 := by
    rcases hc with rfl | rfl
    · exact hb
    · exact (h.dualDim b).trans hb
  exact le_antisymm ((Nat.le_mul_of_pos_left _ (B.C.lPos c)).trans hc1.le) (B.C.arthurPos c)

/-- At a non-tempered row, even a single removed pair gives a proper
presentation with the split even endpoint convention. -/
theorem proper (h : B.PairRemoval x) (hp : B.Presents x) (hn : ¬ x.G.Tempered x.ψ)
    (hnd : ¬ ((B.P x).bad = 0 ∧ Function.Injective (B.P x).block)) :
    ∃ p : B.ProperInduction x, p.t = 1 := by
  obtain ⟨b,s,hb,hs⟩ := h.find_pair hnd
  obtain ⟨y,hxy,rfl,hg⟩ := h.closed b s hb hs
  obtain ⟨e,hl,hr⟩ := h.place_pair y b hb hs hg
  refine ⟨{ residual := y
            same := hxy
            t := 1
            positive := Nat.one_pos
            gl := fun _ => b
            balance := ?_
            boundary := h.boundary hp hn y b hs
            blocks := ?_
            places := e
            keeps := hl
            inserts := hr }, rfl⟩
  · rw [← B.degree x, ← B.degree y, hs]
    simp [ECR.Catalog.dimension, h.dualDim, two_mul, add_assoc]
    exact add_left_comm _ _ _
  · rw [hs]
    simp [Finset.univ_unique]

end PairRemoval
end Langlands.Endoscopy.Classification.PacketTable
