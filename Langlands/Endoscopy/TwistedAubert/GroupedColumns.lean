import Langlands.Endoscopy.TwistedAubert.CoarseOrbits
import Langlands.Endoscopy.TwistedAubert.RowDirection
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Geometric.ProductLeviSupportCut
import Langlands.Representation.Aubert.CutTransitionMaps

/-! # Grouping the central columns into a single block -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Finset
variable {n r : ℕ} {B M : BlockShape n} {P : PairSizes n r} {σ : Equiv.Perm (Fin B.length)}

/-- The columns assigned to each row, in a specified internal order. -/
structure RowRefinement (B M : BlockShape n) where
  inner : BlockRefinement M
  index : ((j : Fin M.length) × Fin (inner j).length) ≃ Fin B.length
  size : ∀ a, (inner a.1).size a.2 = B.size (index a)

namespace RowRefinement
variable (R : RowRefinement B M)

def row (i : Fin B.length) : Fin M.length := (R.index.symm i).1

@[simp] theorem row_index (j : Fin M.length) (k : Fin (R.inner j).length) :
    R.row (R.index ⟨j,k⟩) = j := by simp [row]

/-- The blocks of each row occupy their original consecutive coordinates. -/
def Ordered : Prop := ∀ j k x, M.index j ((R.inner j).index k x) =
  B.index (R.index ⟨j,k⟩) (Fin.cast (R.size ⟨j,k⟩) x)

variable {R}

theorem Ordered.row_block (h : R.Ordered) (a : Fin n) :
    R.row (blockIndex B a) = blockIndex M a := by
  obtain ⟨⟨j,b⟩,rfl⟩ := M.indexEquiv.surjective a
  obtain ⟨⟨k,x⟩,rfl⟩ := (R.inner j).indexEquiv.surjective b
  change R.row (blockIndex B (M.index j ((R.inner j).index k x))) =
    blockIndex M (M.index j ((R.inner j).index k x))
  rw [blockIndex_index,h,blockIndex_index,row_index]

theorem of_cuts (hc : M.cuts ⊆ B.cuts) : ∃ R : RowRefinement B M, R.Ordered := by
  obtain ⟨S,rfl⟩ := Aubert.exists_refinement_of_cuts_subset M B hc
  exact ⟨⟨S,M.flattenBlockEquiv S,fun a => (M.flatten_size_flattenBlockEquiv S a).symm⟩,
    fun j k x => M.index_index_eq_flatten S ⟨j,k⟩ x⟩

theorem parabolic_le (E : Type*) [CommRing E] (hc : M.cuts ⊆ B.cuts) :
    B.parabolic E ≤ M.parabolic E :=
  Aubert.parabolic_le_of_cuts_subset (R := E) hc

end RowRefinement

namespace ColumnOrbits
variable (L : ColumnOrbits B σ P)

private def groupIndex (r : ℕ) (i : Fin B.length) : Fin (2*r+1) :=
  ⟨if i.val < r then i.val else if i.rev.val < r then 2*r - i.rev.val else r,by
    split_ifs <;> omega⟩

private theorem groupIndex_mono : Monotone (groupIndex (B := B) r) := by
  intro i j hij
  simp only [groupIndex,Fin.mk_le_mk,Fin.val_rev]
  split_ifs <;> omega

private theorem groupIndex_pair_iff (ho : L.OutsideIn) (j : Fin B.length) (i : Fin r) (b : Bool) :
    groupIndex (B := B) r j = ⟨if b then 2*r-i.val else i.val,by split <;> omega⟩ ↔
      j = L.index (.inl (i,b)) := by
  have hl := Fintype.card_congr L.index
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hl
  rw [Fin.ext_iff,Fin.ext_iff (a := j),ho]
  cases b <;> simp only [groupIndex,Fin.val_rev,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> omega

private theorem groupIndex_fixed (ho : L.OutsideIn) (a : Fin L.t) :
    groupIndex (B := B) r (L.index (.inr a)) = ⟨r,by omega⟩ := by
  let j := L.index (.inr a)
  have hl : ¬ j.val < r := by
    intro hj
    have he : j = L.index (.inl (⟨j.val,hj⟩,false)) := by
      apply Fin.ext
      rw [ho]
      rfl
    exact Sum.inr_ne_inl (L.index.injective he)
  have hr : ¬ j.rev.val < r := by
    intro hj
    have he : j = L.index (.inl (⟨j.rev.val,hj⟩,true)) := by
      apply Fin.ext
      rw [ho]
      simp only [↓reduceIte,Fin.val_rev]
      omega
    exact Sum.inr_ne_inl (L.index.injective he)
  dsimp only [j] at hl hr
  exact Fin.ext (by simp only [groupIndex, ite_eq_right hl, ite_eq_right hr])

private theorem groupIndex_flip (ho : L.OutsideIn) (j : Fin B.length) :
    groupIndex (B := B) r (σ j) = (groupIndex (B := B) r j).rev := by
  obtain ⟨(⟨i,b⟩|a),rfl⟩ := L.index.surjective j
  · rw [L.pair,(L.groupIndex_pair_iff ho _ i (!b)).mpr rfl,
      (L.groupIndex_pair_iff ho _ i b).mpr rfl]
    apply Fin.ext
    cases b <;> simp only [Fin.val_rev,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte] <;> omega
  · rw [L.fixed,L.groupIndex_fixed ho]
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

private theorem groupIndex_surj (ho : L.OutsideIn) (ht : 0 < L.t) :
    Function.Surjective (groupIndex (B := B) r) := by
  intro j
  rcases lt_trichotomy j.val r with h|h|h
  · let i : Fin r := ⟨j.val,h⟩
    refine ⟨L.index (.inl (i,false)),?_⟩
    rw [(L.groupIndex_pair_iff ho _ i false).mpr rfl]
    rfl
  · refine ⟨L.index (.inr ⟨0,ht⟩),?_⟩
    rw [L.groupIndex_fixed ho]
    exact Fin.ext h.symm
  · let i : Fin r := ⟨2*r-j.val,by omega⟩
    refine ⟨L.index (.inl (i,true)),?_⟩
    rw [(L.groupIndex_pair_iff ho _ i true).mpr rfl]
    apply Fin.ext
    simp only [i,↓reduceIte]
    omega

set_option maxHeartbeats 1000000 in
/-- Merge all fixed columns while keeping each two-element orbit at the two ends. -/
theorem grouped (ho : L.OutsideIn) (ht : 0 < L.t) :
    ∃ M : BlockShape n, M.reverse = M ∧ M.cuts ⊆ B.cuts ∧ L.Isolates M ∧
      ∃ R : RowRefinement B M, R.Ordered ∧ ∀ j, R.row (σ j) = (R.row j).rev := by
  let q := groupIndex (B := B) r
  let M : BlockShape n := {
    length := 2*r+1
    size := fun j => ∑ i, if q i = j then B.size i else 0
    positive := fun j => by
      obtain ⟨i,rfl⟩ := L.groupIndex_surj ho ht j
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [q,B.positive]⟩
    sum_eq := by rw [sum_comm]; simpa using B.sum_eq }
  let x : RowAssignment B M := ⟨q,fun _ => rfl⟩
  have hsort : x.cell.val.val.symm = Equiv.refl _ :=
    x.cell_sort.trans (Tuple.sort_eq_refl_iff_monotone.mpr
      (groupIndex_mono.comp (blockIndex_monotone B)))
  have hq (a : Fin n) : blockIndex M a = q (blockIndex B a) := by
    have he := x.cell_label (x.cell.val.val.symm a)
    rw [Equiv.apply_symm_apply,hsort] at he
    exact he
  have hm : M.reverse = M := by
    apply BlockShape.ext_of_size (B₁ := M.reverse) (B₂ := M) rfl
    intro j
    change Fin (2*r+1) at j
    change (∑ i, if q i = j.rev then B.size i else 0) = ∑ i, if q i = j then B.size i else 0
    rw [← Equiv.sum_comp σ]
    apply sum_congr rfl
    intro i _
    rw [← L.size_eq i, show q (σ i) = (q i).rev from L.groupIndex_flip ho i]
    simp only [Fin.rev_injective.eq_iff]
  have hc : M.cuts ⊆ B.cuts := by
    apply (blockWeyl_le_iff_cuts_subset M B).mp
    intro w hw a
    rw [hq,hq,hw]
  obtain ⟨R,hR⟩ := RowRefinement.of_cuts hc
  refine ⟨M,hm,hc,?_,R,hR,?_⟩
  · intro i b a a' ha ha'
    rw [hq,hq,ha] at ha'
    have he : q (L.index (.inl (i,!b))) = (q (L.index (.inl (i,b)))).rev := by
      rw [← L.pair]
      exact L.groupIndex_flip ho _
    rw [← he] at ha'
    exact (L.groupIndex_pair_iff ho _ i (!b)).mp
      (ha'.trans ((L.groupIndex_pair_iff ho _ i (!b)).mpr rfl))
  · have hr (i : Fin B.length) : R.row i = q i := by
      have he := (hR.row_block (B.index i ⟨0,B.positive i⟩)).trans (hq _)
      rwa [blockIndex_index] at he
    intro i
    rw [hr,hr]
    exact L.groupIndex_flip ho i

end ColumnOrbits
end Langlands.Endoscopy.TwistedAubert
