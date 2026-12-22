import Langlands.Endoscopy.CoTempered.StarPacketInitial
import Langlands.Endoscopy.CoTempered.InitialPeelProof
import Langlands.Endoscopy.CoTempered.InitialRecoveryProof
import Langlands.Endoscopy.CoTempered.HighlyNonTemperedStar

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe u g r i o l w v a
variable {W : Type w} {Λ : Type l}

private theorem extraEq (b : W) (k : ℕ) : initialExtra b k =
    2 • (Multiset.range k).map (fun j : ℕ => (b, 2*(k : ℤ) - 2*j, 1)) := by
  induction k with
  | zero => simp [initialExtra]
  | succ k ih =>
    rw [initialExtra,ih,show k+1 = 1+k by omega,Multiset.range_add,Multiset.map_add,
      Multiset.map_map]
    have h : (fun j : ℕ => (b,2*((1+k : ℕ) : ℤ)-2*j,(1 : ℕ))) ∘ (1+·) =
        fun j : ℕ => (b, 2*(k : ℤ) - 2*j, (1 : ℕ)) := by
      funext j
      simp only [Function.comp_apply,Prod.mk.injEq,true_and,and_true]
      omega
    rw [h]
    simp [initialPoint,Multiset.range_succ,two_nsmul,Multiset.cons_add,Multiset.add_cons]

theorem recordHnt (f : Λ → W) (ρ : Λ) (a b : ℕ+) (ha : a.val = 1) (hb : ¬ Even b.val)
    (m : HalfMultisegment Λ) :
    (m.hnt ρ a b).map (recordSegment f) =
      m.map (recordSegment f) + initialExtra (f ρ) (b.val / 2) := by
  rw [HalfMultisegment.hnt,Multiset.map_add,HalfMultisegment.doubled,extraEq,
    two_nsmul,Multiset.map_add,Multiset.map_map,two_nsmul]
  have h : recordSegment f ∘ HalfSegment.translate ρ a b =
      fun j : ℕ => (f ρ, 2*((b.val / 2 : ℕ) : ℤ) - 2*j, (1 : ℕ)) := by
    funext j
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hb
    simp only [Function.comp_apply,recordSegment,HalfSegment.translate,Prod.mk.injEq,ha,
      true_and,and_true]
    omega
  rw [h]

theorem gaps_mono (φ : Multiset (W × ℕ)) (b : W) :
    initialGaps φ ⊆ initialGaps (φ + Multiset.replicate 2 (b,1)) := by
  intro c hc
  obtain ⟨he,hp⟩ := Finset.mem_sdiff.mp hc
  have hy : initialY φ c = 0 := Nat.eq_zero_of_not_pos (fun h => hp (Finset.mem_filter.mpr ⟨he,h⟩))
  obtain ⟨hm,hc'⟩ := mem_initialEven.mp he
  have hl : lengths (φ + Multiset.replicate 2 (b,1)) c = lengths φ c := by
    ext d
    rw [mem_lengths,mem_lengths,Multiset.mem_add,Multiset.mem_replicate]
    exact ⟨fun h => h.elim id (fun h => (Prod.mk.inj h.2).2.symm ▸ hm),Or.inl⟩
  refine Finset.mem_sdiff.mpr ⟨mem_initialEven.mpr ⟨Multiset.mem_add.mpr (Or.inl hm),?_⟩,?_⟩
  · rw [Multiset.count_add,Multiset.count_replicate]
    split
    · exact hc'.add even_two
    · rwa [add_zero]
  · have hy' : initialY (φ + Multiset.replicate 2 (b,1)) c = 0 := by
      unfold initialY; rw [hl]; exact hy
    exact fun h => (Nat.ne_of_gt (Finset.mem_filter.mp h).2) hy'

theorem initialMove {T : Type v} {U : Type a} {D' : W → ℕ → Module.End ℕ (U →₀ ℕ)}
    {res : U → T} {seg : U → Multiset (W × ℤ × ℕ)} {emb : U → List (W × ℤ × ℕ) → T → Prop}
    (E : InitialOpposite D' res seg emb) (φ : Multiset (W × ℕ)) (b : W) (k : ℕ) (p : U)
    (hp : seg p = initialStandard φ + initialExtra b k) (q : U)
    (h : pairJacquet D' b k (single p 1) = single q (2 ^ k)) : res q = res p := by
  obtain ⟨s,hs,_,hr⟩ := initialPeel _ _ _ _ E (initialStandard φ) b k p (by
    intro x hx
    obtain ⟨c,hc,hx⟩ := Multiset.mem_sum.mp hx
    exact ⟨c,_,(Finset.mem_filter.mp hc).2,Multiset.mem_singleton.mp hx⟩) hp
  have he : s = q := by
    by_contra hn
    rw [h,single_le_iff,single_eq_of_ne hn] at hs
    omega
  exact he ▸ hr

end Langlands.Endoscopy.CoTempered
