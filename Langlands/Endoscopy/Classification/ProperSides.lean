import Langlands.Endoscopy.Classification.WordPairs
import Langlands.Endoscopy.Classification.FreshBlocks

/-! # The ordered splits missed by proper residual component groups -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x} {s : A (B.P x).I}

/-- Multiplicity at most one for each self-dual block on each side before twisting. -/
def SimpleSides (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) : Prop :=
  ∀ b, B.C.dualConj b = b → ((B.P x).plus s).count b ≤ 1 ∧ ((B.P x).minus s).count b ≤ 1

/-- Membership in the residual image is tested after taking the component quotient. -/
def Presentation.Padded (p : B.Presentation x) (s : A (B.P x).I) : Prop :=
  ∃ t, (B.P x).family.centralRelations.mkQ s = (B.P x).family.centralRelations.mkQ (pad p.keep t)

namespace Presentation.FreshBlocks
open private PairRemoval.count_good from Langlands.Endoscopy.Classification.PairRemoval

theorem count (h : p.FreshBlocks) (j : Fin p.t) : (B.P x).blocks.count (p.gl j) = 2 := by
  have e := PairRemoval.count_good (B.P x) (p.gl j)
  rw [ite_eq_left (h.good j)] at e
  have hs : Fintype.card {k // (B.P x).block k = p.gl j} =
      ∑ k, if (B.P x).block k = p.gl j then 1 else 0 := by simp [Fintype.card_subtype]
  rw [← e,hs,← Equiv.sum_comp p.places,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have ha (k) : (B.P p.residual).block k ≠ p.gl j := (h.newType j k).symm
  simp only [p.keeps,ha,↓reduceIte,Finset.sum_const_zero,zero_add,Fintype.sum_bool,p.inserts]
  rw [Finset.sum_eq_single ⟨j,h.good j⟩]
  · simp
  · intro k _ hk
    have ne : p.gl k.val ≠ p.gl j := fun he => hk (Subtype.ext (h.distinct he))
    simp [ne]
  · simp

theorem detect_minus (h : p.FreshBlocks) (j : Fin p.t) (s : A (B.P x).I) :
    h.detect j ((B.P x).family.centralRelations.mkQ s) = (((B.P x).minus s).count (p.gl j) : ZMod 2) := by
  change (∑ k, if (B.P x).block k = p.gl j then s k else 0) = _
  rw [ECR.Parameter.minus,Multiset.count_map]
  change _ = ((Finset.univ.filter (fun k => s k ≠ 0) |>.filter (fun k => p.gl j = (B.P x).block k)).card : ZMod 2)
  rw [Finset.natCast_card_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases₂ (s k) with hk | hk <;> simp [hk,eq_comm]

theorem detect_arthur (h : p.FreshBlocks) (j : Fin p.t) :
    h.detect j ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) = 0 := by
  have ht : 0 < p.t := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [← (p.proper ht).shift]
  exact h.detect_residual j ((B.P p.residual).family.centralRelations.mkQ (B.P p.residual).sArthur)

end Presentation.FreshBlocks

namespace SimpleSides
open private ProperInduction.total from Langlands.Endoscopy.Classification.ResidualInductionProof

private theorem counts (s : A (B.P x).I) (b : B.C.Block) :
    ((B.P x).plus s).count b + ((B.P x).minus s).count b = (B.P x).blocks.count b := by
  rw [← Multiset.count_add,ProperInduction.total]

private theorem gl_counts (h : B.SimpleSides x s) (p : B.Presentation x) (j : Fin p.t) :
    ((B.P x).minus s).count (p.gl j) = 1 ∧ (B.P p.residual).blocks.count (p.gl j) = 0 ∧
    (Finset.univ.val.map p.gl).count (p.gl j) = 1 := by
  obtain ⟨hl,hr⟩ := h _ (p.selfDual j)
  have e := counts s (p.gl j)
  have hj := Multiset.count_pos.mpr (Multiset.mem_map_of_mem p.gl (Finset.mem_univ_val j))
  rw [p.blocks,show B.C.dualConj ∘ p.gl = p.gl from funext p.selfDual,
    Multiset.count_add,Multiset.count_add] at e
  omega

theorem fresh (h : B.SimpleSides x s) (p : B.Presentation x) : p.FreshBlocks := by
  constructor
  · intro j
    have hm := Multiset.count_pos.mp (show 0 < ((B.P x).minus s).count (p.gl j) by
      rw [(h.gl_counts p j).1]; exact Nat.one_pos)
    obtain ⟨k,_,e⟩ := Multiset.mem_map.mp hm
    exact e ▸ (B.P x).good k
  · have hd : (Finset.univ.val.map p.gl).Nodup := by
      apply Multiset.nodup_iff_count_eq_one.mpr
      intro b hb
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
      exact (h.gl_counts p j).2.2
    exact fun {j k} => Multiset.inj_on_of_nodup_map hd j (Finset.mem_univ_val j) k (Finset.mem_univ_val k)
  · intro j k he
    have hm : p.gl j ∈ (B.P p.residual).blocks := by
      rw [he,ECR.Parameter.blocks,ECR.Catalog.expand,Multiset.mem_add,Multiset.mem_add]
      exact .inl (.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ_val k)))
    exact (Multiset.count_pos.mpr hm).ne' (h.gl_counts p j).2.1

theorem no_padding (h : B.SimpleSides x s) (hp : 0 < p.t) : ¬ p.Padded s := by
  rintro ⟨t,ht⟩
  let j : Fin p.t := ⟨0,hp⟩
  have e := (h.fresh p).detect_minus j s
  rw [ht,(h.gl_counts p j).1,Nat.cast_one] at e
  exact one_ne_zero (e.symm.trans ((h.fresh p).detect_residual j ((B.P p.residual).family.centralRelations.mkQ t)))

/-- Every word over the shifted class flips all GL factors. -/
theorem flip (h : B.SimpleSides x s) (w : p.Word)
    (hw : (B.P x).family.centralRelations.mkQ (p.component w) =
      (B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) (j : Fin p.t) : w.flip j = 1 := by
  have e := (h.fresh p).detect_word j (p.word w)
  rw [p.componentHom_word] at e
  change (h.fresh p).detect j ((B.P x).family.centralRelations.mkQ (p.component w)) = w.flip j at e
  rw [← e,hw,map_add,map_add,Presentation.FreshBlocks.detect_arthur,add_zero,
    Presentation.FreshBlocks.detect_minus,(h.gl_counts p j).1,Nat.cast_one]

private theorem one (hp : p.t = 1) (hn : ¬ p.Padded s) (j : Fin p.t) :
    ((B.P x).plus s).count (p.gl j) = 1 ∧ ((B.P x).minus s).count (p.gl j) = 1 := by
  have hf : p.FreshBlocks := by
    apply Presentation.freshBlocks_of_one hp
    intro hc
    obtain ⟨b,hb⟩ := hc.surjective ((B.P x).family.centralRelations.mkQ s)
    obtain ⟨t,rfl⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective b
    exact hn ⟨t,hb.symm⟩
  have hdet : hf.detect j ((B.P x).family.centralRelations.mkQ s) ≠ 0 := by
    intro he
    obtain ⟨w,hw⟩ := p.word_lifts ((B.P x).family.centralRelations.mkQ s)
    have hw' := hf.detect_word j (p.word w)
    rw [p.componentHom_word] at hw'
    change hf.detect j ((B.P x).family.centralRelations.mkQ (p.component w)) = w.flip j at hw'
    rw [hw,he] at hw'
    have hz (k : Fin p.t) : w.flip k = 0 := (show k = j from Fin.ext (by omega)) ▸ hw'.symm
    apply hn
    refine ⟨w.s₀,hw.symm.trans ?_⟩
    simp only [Presentation.component,hz,zero_smul,Finset.sum_const_zero,add_zero]
  rw [hf.detect_minus] at hdet
  have hc := counts s (p.gl j)
  rw [hf.count] at hc
  have h0 : ((B.P x).minus s).count (p.gl j) ≠ 0 := by intro e; simp [e] at hdet
  have h2 : ((B.P x).minus s).count (p.gl j) ≠ 2 := by
    intro e
    apply hdet
    rw [e]
    decide
  omega

/-- It suffices to check the images of presentations removing a single GL block. -/
theorem iff_no_single (h : B.PairRemoval x) (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hi : Function.Injective B.C.dualConj) :
    B.SimpleSides x s ↔ ∀ p : B.Presentation x, p.t = 1 → ¬ p.Padded s := by
  refine ⟨fun hh p e => hh.no_padding (p := p) (by omega),fun hn b hb => ?_⟩
  by_cases hc : 2 ≤ (B.P x).blocks.count b
  · obtain ⟨q,hq,hb⟩ := h.single hp ht hi hb hc
    let j : Fin q.t := ⟨0,by omega⟩
    have e := one hq (hn q hq) j
    rw [hb j] at e
    exact ⟨e.1.le,e.2.le⟩
  have e := counts s b
  omega

end SimpleSides
end Langlands.Endoscopy.Classification.PacketTable
