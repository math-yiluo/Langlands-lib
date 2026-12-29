import Langlands.Endoscopy.Classification.ProperFlip

/-! # Placing a removed pair on a single side of the actual split -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Presentation
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {s : A (B.P x).I} {δ : ZMod 2}

/-- Move only the occurrence labels, preserving each block type. -/
def movePlaces (p : B.Presentation x) (σ : Equiv.Perm (B.P x).I)
    (h : ∀ i, (B.P x).block (σ i) = (B.P x).block i) : B.Presentation x := { p with
  places := p.places.trans σ
  keeps k := (h _).trans (p.keeps k)
  inserts j b := (h _).trans (p.inserts j b) }

/-- The new GL pairs all lie on side `δ`. Side zero is positive, and
includes all blocks outside the good family. -/
structure Together (p : B.Presentation x) (s : A (B.P x).I) (δ : ZMod 2) : Prop where
  good : δ ≠ 0 → ∀ j, B.C.goodType (B.P x).group (p.gl j)
  at_pair : ∀ j b, s (p.places (.inr (j,b))) = δ

theorem Together.lift (h : p.Together s δ) :
    (B.P x).family.centralRelations.mkQ s =
      (B.P x).family.centralRelations.mkQ (pad p.keep (project p.keep s)) := by
  refine (p.pairWord_class s).symm.trans ?_
  have hf (j : {k // B.C.goodType (B.P x).group (p.gl k)}) :
      (p.pairWord s).flip j.val = 0 := by
    simp [pairWord,h.at_pair,CharTwo.add_self_eq_zero]
  simp only [component,hf,zero_smul,Finset.sum_const_zero,add_zero]
  rfl

theorem Together.pad_eq (h : p.Together s 0) : pad p.keep (project p.keep s) = s := by
  funext i
  obtain ⟨k,rfl⟩ := p.places.surjective i
  rcases k with k | ⟨j,b⟩
  · exact congrFun (project_pad p.keep (project p.keep s)) k
  rw [h.at_pair]
  change (∑ k, s (p.keep k) • e (p.keep k)) (p.places (.inr (j,b))) = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp [e]

private theorem mapped_sum {J : Type*} (u : Finset J) (a : J → B.C.Block) :
    u.val.map a = ∑ j ∈ u, ({a j} : Multiset B.C.Block) := by
  rw [← Multiset.sum_map_singleton (u.val.map a),Multiset.map_map]
  rfl

private theorem minus_sum (P : ECR.Parameter.{u,v,w,i} B.C) (t : A P.I) :
    P.minus t = ∑ j, if t j ≠ 0 then ({P.block j} : Multiset B.C.Block) else 0 := by
  rw [ECR.Parameter.minus,mapped_sum,Finset.sum_filter]

/-- Both halves with their original multiplicities. -/
abbrev added (p : B.Presentation x) : Multiset B.C.Block :=
  Finset.univ.val.map p.gl + Finset.univ.val.map (B.C.dualConj ∘ p.gl)

theorem Together.minus (h : p.Together s δ) :
    (B.P x).minus s = (B.P p.residual).minus (project p.keep s) +
      if δ = 0 then 0 else p.added := by
  rw [minus_sum,← Equiv.sum_comp p.places,Fintype.sum_sum_type,Fintype.sum_prod_type,
    minus_sum]
  congr 1
  · simp only [p.keeps]; rfl
  by_cases hd : δ = 0
  · simp [h.at_pair,hd]
  let E : Fin p.t ≃ {j // B.C.goodType (B.P x).group (p.gl j)} :=
    ⟨fun j => ⟨j,h.good hd j⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp E,ite_eq_right hd,added,show B.C.dualConj ∘ p.gl = p.gl from funext p.selfDual,
    mapped_sum,← Finset.sum_add_distrib]
  simp only [Fintype.sum_bool,h.at_pair,ne_eq,hd,not_false_eq_true,↓reduceIte,p.inserts]
  rfl

open private ProperInduction.total from Langlands.Endoscopy.Classification.ResidualInductionProof

theorem Together.plus (h : p.Together s δ) :
    (B.P x).plus s = (B.P p.residual).plus (project p.keep s) +
      if δ = 0 then p.added else 0 := by
  apply add_right_cancel (b := (B.P x).minus s)
  rw [ProperInduction.total,p.blocks,← ProperInduction.total (B.P p.residual) (project p.keep s),
    h.minus,added]
  split <;> rw [add_zero] <;> ac_rfl

/-- A single pair admitting a padded class can be placed on one side
without changing the actual split or the residual key. -/
theorem Padded.together (h : p.Padded s) (ht : p.t = 1) :
    ∃ (σ : Equiv.Perm (B.P x).I) (he : ∀ i, (B.P x).block (σ i) = (B.P x).block i)
      (δ : ZMod 2), (p.movePlaces σ he).Together s δ := by
  let j : Fin p.t := ⟨0,by omega⟩
  have uniq (k : Fin p.t) : k = j := Fin.ext (by omega)
  by_cases hg : B.C.goodType (B.P x).group (p.gl j)
  case neg =>
    refine ⟨Equiv.refl _,fun _ => rfl,0,fun hn => (hn rfl).elim,?_⟩
    rintro ⟨k,hk⟩
    exact (hg (uniq k ▸ hk : B.C.goodType (B.P x).group (p.gl j))).elim
  let a (b : Bool) := p.places (.inr (⟨j,hg⟩,b))
  have allGood (k : Fin p.t) : B.C.goodType (B.P x).group (p.gl k) := uniq k ▸ hg
  suffices ∃ (σ : Equiv.Perm (B.P x).I), (∀ i, (B.P x).block (σ i) = (B.P x).block i) ∧
      ∃ δ, ∀ b, s (σ (a b)) = δ by
    obtain ⟨σ,he,δ,hd⟩ := this
    refine ⟨σ,he,δ,fun _ => allGood,?_⟩
    rintro ⟨k,hk⟩ b
    obtain rfl := uniq k
    exact hd b
  by_cases heq : s (a true) = s (a false)
  · exact ⟨Equiv.refl _,fun _ => rfl,s (a false),fun b => by cases b; exact rfl; exact heq⟩
  have hcov : (p.proper (ht.symm ▸ Nat.one_pos)).Covered := by
    by_contra hn
    have hf := freshBlocks_of_one ht hn
    obtain ⟨t,hts⟩ := h
    have hw := hf.detect_word j (p.word (p.pairWord s))
    rw [p.componentHom_word] at hw
    change hf.detect j ((B.P x).family.centralRelations.mkQ (p.component (p.pairWord s))) =
      (p.pairWord s).flip j at hw
    rw [p.pairWord_class,hts] at hw
    have hz := hw.symm.trans (hf.detect_residual j ((B.P p.residual).family.centralRelations.mkQ t))
    have aux : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    apply heq
    apply aux
    simpa only [pairWord,dite_eq_left hg] using hz
  obtain ⟨k,hk⟩ := hcov j hg
  have cover : ∀ x y z : ZMod 2, x ≠ y → x = z ∨ y = z := by decide
  obtain ⟨b,hb⟩ : ∃ b : Bool, s (a (!b)) = s (p.keep k) := by
    rcases cover _ _ (s (p.keep k)) heq with e | e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  refine ⟨Equiv.swap (a b) (p.keep k),?_,s (p.keep k),?_⟩
  · have he : (B.P x).block (a b) = (B.P x).block (p.keep k) :=
      (p.inserts ⟨j,hg⟩ b).trans (hk.trans (p.keeps k).symm)
    intro i
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · exact h₁ ▸ he.symm
    · exact h₂ ▸ he
    · rfl
  intro c
  by_cases e : c = b
  · rw [e,Equiv.swap_apply_left]
  have h₁ : a c ≠ a b := by simp [a,e]
  have h₂ : a c ≠ p.keep k := fun e => Sum.inr_ne_inl (p.places.injective e)
  have hc : c = !b := by cases c <;> cases b <;> first | rfl | exact (e rfl).elim
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,hc]
  exact hb

theorem exists_together (h : B.PairRemoval x) (hp : B.Presents x) (ht : ¬ x.G.Tempered x.ψ)
    (hi : Function.Injective B.C.dualConj) :
    ¬ B.SimpleSides x s ↔ ∃ p : B.Presentation x, p.t = 1 ∧ ∃ δ, p.Together s δ := by
  rw [SimpleSides.iff_no_single h hp ht hi]
  push Not
  constructor
  · rintro ⟨q,hq,hs⟩
    obtain ⟨σ,he,δ,hd⟩ := hs.together hq
    exact ⟨q.movePlaces σ he,hq,δ,hd⟩
  rintro ⟨q,hq,δ,hd⟩
  exact ⟨q,hq,project q.keep s,hd.lift⟩

end Langlands.Endoscopy.Classification.PacketTable.Presentation
