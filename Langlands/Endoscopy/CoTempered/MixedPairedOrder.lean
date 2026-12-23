import Langlands.Endoscopy.Parameter.DualPairs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-! # Ordering paired constituents around distinct fixed points -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.DualPairs
variable {α : Type*} {D : α → α} {M : Multiset α} {w : α → ℝ}

/-- A sorted enumeration of an invariant multiset, with an index for its pairs
and the distinct fixed occurrences left over in the middle. -/
structure PairedOrder (D : α → α) (M : Multiset α) (w : α → ℝ) where
  left : List α
  middle : List α
  labeling : Labeling D M left middle
  sorted : (left ++ middle ++ (left.map D).reverse).Pairwise (fun a b => w a ≤ w b)

namespace PairedOrder

private theorem orient (hD : Function.Involutive D) (hw : ∀ a ∈ M, w (D a) = -w a)
    (L : Multiset α) (hL : ∀ a ∈ L, a ∈ M) :
    ∃ U : Multiset α, U + U.map D = L + L.map D ∧ ∀ a ∈ U, w a ≤ 0 := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0,rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨U,he,hu⟩ := ih (fun x hx => hL x (Multiset.mem_cons_of_mem hx))
    by_cases h : w a ≤ 0
    · exact ⟨a ::ₘ U,by rw [Multiset.map_cons,Multiset.map_cons,Multiset.cons_add,
        Multiset.cons_add,Multiset.add_cons,Multiset.add_cons,he],by simpa using And.intro h hu⟩
    · have ha : w (D a) ≤ 0 := by
        rw [hw a (hL a (Multiset.mem_cons_self _ _))]
        exact neg_nonpos.mpr (le_of_not_ge h)
      refine ⟨D a ::ₘ U,?_,by simpa using And.intro ha hu⟩
      rw [Multiset.map_cons,Multiset.map_cons,hD a,Multiset.cons_add,Multiset.cons_add,
        Multiset.add_cons,Multiset.add_cons,he,Multiset.cons_swap]

/-- A real weight reversed by the involution admits a nondecreasing paired order. -/
theorem exists_order (hD : Function.Involutive D) (hM : M.map D = M)
    (hw : ∀ a ∈ M, w (D a) = -w a) : Nonempty (PairedOrder D M w) := by
  classical
  obtain ⟨L,S,h,hs,hf⟩ := exists_labeling D M hD hM
  obtain ⟨U,hu,hneg⟩ := orient hD hw L (by
    intro x hx
    rw [h]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hx))))
  let a := U.toList.mergeSort (fun x y => decide (w x ≤ w y))
  let b := S.toList
  have ha : (a : Multiset α) = U :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList _)
  have hb : (b : Multiset α) = S := Multiset.coe_toList _
  have lab : Labeling D M a b := by
    rw [ha,hb]
    exact ⟨by rw [hu,h],hs,hf⟩
  have hsort : a.Pairwise (fun x y => w x ≤ w y) := by
    simpa only [a,decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun x y : α => decide (w x ≤ w y))
      (fun x y z hxy hyz => decide_eq_true (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
      (fun x y => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _) U.toList
  have hleft (x) (hx : x ∈ a) : w x ≤ 0 := hneg x (ha ▸ Multiset.mem_coe.mpr hx)
  have hanti (x) (hx : x ∈ a) : w (D x) = -w x := by
    apply hw
    rw [lab.1]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr hx))))
  have hzero (y) (hy : y ∈ b) : w y = 0 := by
    have hy' := Multiset.mem_coe.mpr hy
    have he := hw y (by rw [lab.1]; exact Multiset.mem_add.mpr (.inr hy'))
    rw [lab.2.2 y hy'] at he
    exact eq_zero_of_neg_eq he.symm
  refine ⟨⟨a,b,lab,?_⟩⟩
  rw [List.pairwise_append,List.pairwise_append,List.pairwise_reverse,List.pairwise_map]
  refine ⟨⟨hsort,?_,?_⟩,?_,?_⟩
  · exact List.pairwise_of_forall_mem_list fun x hx y hy =>
      le_of_eq ((hzero x hx).trans (hzero y hy).symm)
  · intro x hx y hy
    exact (hleft x hx).trans_eq (hzero y hy).symm
  · exact hsort.imp_of_mem fun {x y} hx hy hxy => by
      rw [hanti x hx,hanti y hy]
      exact neg_le_neg hxy
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    rw [hanti z hz]
    apply le_trans _ (neg_nonneg.mpr (hleft z hz))
    exact (List.mem_append.mp hx).elim (hleft x) fun hx => (hzero x hx).le

variable (O : PairedOrder D M w)

abbrev entries := O.left ++ O.middle ++ (O.left.map D).reverse

theorem content : (O.entries : Multiset α) = M := by
  rw [entries,← Multiset.coe_add,← Multiset.coe_add,Multiset.coe_reverse,← Multiset.map_coe,
    add_right_comm]
  exact O.labeling.1.symm

theorem count (hD : Function.Involutive D) : pairCount D M = O.left.length :=
  O.labeling.pairCount_eq hD

private def position : ((Fin O.left.length × Bool) ⊕ Fin O.middle.length) → Fin O.entries.length
  | .inl (i,false) => ⟨i, by simp [entries]; omega⟩
  | .inl (i,true) => ⟨O.entries.length - 1 - i.val, by simp [entries]; omega⟩
  | .inr j => ⟨O.left.length + j.val, by simp [entries]; omega⟩

/-- Place the two occurrences of each pair in opposite positions. -/
def index : ((Fin O.left.length × Bool) ⊕ Fin O.middle.length) ≃ Fin O.entries.length := by
  refine Equiv.ofBijective O.position ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · rintro (⟨i,_|_⟩|i) (⟨j,_|_⟩|j) h <;>
      simp only [position,entries,List.length_append,List.length_reverse,List.length_map,
        Fin.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h ⊢ <;>
      (try simp) <;> omega
  · simp [entries]; omega

theorem opposite (i : Fin O.left.length) (b : Bool) :
    (O.index (.inl (i,b))).val = if b then O.entries.length - 1 - i.val else i.val := by
  cases b <;> rfl

theorem first (i : Fin O.left.length) : O.entries.get (O.index (.inl (i,false))) = O.left.get i := by
  simp only [List.get_eq_getElem,O.opposite,Bool.false_eq_true, ↓reduceIte,entries]
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left i.isLt]

theorem last (i : Fin O.left.length) :
    O.entries.get (O.index (.inl (i,true))) = D (O.left.get i) := by
  simp only [List.get_eq_getElem,O.opposite,↓reduceIte,entries,List.length_append,
    List.length_reverse,List.length_map]
  rw [List.getElem_append_right (by simp; omega),List.getElem_reverse,List.getElem_map]
  congr 2
  simp; omega

theorem center (j : Fin O.middle.length) : O.entries.get (O.index (.inr j)) = O.middle.get j := by
  have he : (O.index (.inr j)).val = O.left.length + j.val := rfl
  simp only [List.get_eq_getElem,he,entries]
  rw [List.getElem_append_left (by simp),List.getElem_append_right (by omega)]
  simp

/-- The involution exchanging the members of each pair and fixing the middle. -/
def mate : Equiv.Perm (Fin O.entries.length) :=
  let flip : Equiv.Perm Bool := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩
  let f := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin O.left.length)) flip)
    (Equiv.refl (Fin O.middle.length))
  O.index.symm.trans (f.trans O.index)

theorem mate_pair (i : Fin O.left.length) (b : Bool) :
    O.mate (O.index (.inl (i,b))) = O.index (.inl (i,!b)) := by
  simp only [mate,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem mate_fixed (j : Fin O.middle.length) : O.mate (O.index (.inr j)) = O.index (.inr j) := by
  simp only [mate,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem mate_get (hD : Function.Involutive D) (i : Fin O.entries.length) :
    O.entries.get (O.mate i) = D (O.entries.get i) := by
  obtain ⟨(⟨a,_|_⟩|a),rfl⟩ := O.index.surjective i
  · rw [O.mate_pair, Bool.not_false, O.last, O.first]
  · rw [O.mate_pair, Bool.not_true, O.first, O.last, hD]
  · rw [O.mate_fixed, O.center]
    exact (O.labeling.2.2 _ (Multiset.mem_coe.mpr (List.get_mem _ _))).symm

end PairedOrder
end Langlands.Endoscopy.Parameter.DualPairs
