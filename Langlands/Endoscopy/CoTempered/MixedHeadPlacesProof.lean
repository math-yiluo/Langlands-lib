import Langlands.Endoscopy.CoTempered.MixedHeadPlaces

/-! # Computing both sides of a split after adding good occurrences -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Packet Parameter
open scoped Classical
universe u v w i
namespace MixedHead.Places
variable {C : ECR.Catalog.{u,v,w}} {X Y : ECR.Parameter.{u,v,w,i} C}
    {J : Type} [Fintype J] {S : J → C.Block} (P : Places X Y S)

private theorem enumerate {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ a ∈ s, ({f a} : Multiset β) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map]
  rfl

private theorem split_total (X : ECR.Parameter.{u,v,w,i} C) (s : A X.I) :
    X.plus s + X.minus s = X.blocks := by
  have h : (Finset.univ.filter fun j => s j = 0).val +
      (Finset.univ.filter fun j => s j ≠ 0).val = Finset.univ.val :=
    Multiset.filter_add_not (fun j => s j = 0) _
  rw [ECR.Parameter.plus, ECR.Parameter.minus, add_right_comm, add_assoc X.bad,
    ← Multiset.map_add, h]
  rfl

private theorem negative (s : A Y.I) (a : ZMod 2) (hs : ∀ j, s (P.added j) = a) :
    Y.minus s = X.minus (P.erase s) + (if a = 0 then 0 else Finset.univ.val.map S) := by
  unfold ECR.Parameter.minus
  rw [enumerate, Finset.sum_filter, ← Equiv.sum_comp P.idx, Fintype.sum_sum_type,
    enumerate, Finset.sum_filter, enumerate]
  unfold added at hs
  simp only [P.old, P.new, hs]
  by_cases h : a = 0 <;> simp only [h, ne_eq, not_true, ite_false, ite_true, not_false_eq_true,
    Finset.sum_const_zero] <;> rfl

private theorem determinant (s : A Y.I) (a : ZMod 2) (hs : ∀ j, s (P.added j) = a) :
    Y.family.det s = X.family.det (P.erase s) + a * (C.dimension (Finset.univ.val.map S) : ZMod 2) := by
  change (∑ j, s j * (C.dim (Y.block j) : ZMod 2)) =
    (∑ j, P.erase s j * (C.dim (X.block j) : ZMod 2)) + _
  rw [← Equiv.sum_comp P.idx, Fintype.sum_sum_type, ECR.Catalog.dimension, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum, Nat.cast_sum, Finset.mul_sum]
  unfold added at hs
  simp only [P.old, P.new, hs]
  rfl

private theorem arthur (h : ∀ j, C.arthurDim (X.block j) = 1)
    (he : ∀ j, Even (C.arthurDim (S j))) : Y.sArthur = ∑ j, e (P.added j) := by
  rw [ECR.Parameter.sArthur, Finset.sum_filter, ← Equiv.sum_comp P.idx, Fintype.sum_sum_type]
  simp [P.old, P.new, h, he, added]

end MixedHead.Places
open MixedHead

/-- Place the old and new good occurrences, then compute restriction, the Arthur element,
determinant parity and the two untwisted parts for every such placement. -/
theorem mixedHeadPlaces : MixedHeadPlacesStatement.{u,v,w,i} := by
  intro C X Y J inst S
  constructor
  · intro sign good total
    let q := C.goodType Y.group
    let f := Sum.elim X.block S
    have extra : (Finset.univ.val.map S).filter q = Finset.univ.val.map S := by
      apply Multiset.filter_eq_self.mpr
      intro b hb
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
      exact good j
    have eq : Finset.univ.val.map f = Finset.univ.val.map Y.block := by
      rw [map_univ_sum, ← Restores.filter_good Y q (fun _ => Iff.rfl), total,
        Multiset.filter_add, Restores.filter_good X q sign, extra]
      rfl
    obtain ⟨idx, hidx⟩ := exists_equiv_of_map_univ_eq _ _ eq
    exact ⟨⟨idx, fun j => hidx (.inl j), fun j => hidx (.inr j), total⟩⟩
  intro P
  refine ⟨?_, ?_, P.arthur, ?_⟩
  · intro j
    funext k
    change e (P.idx (.inl j)) (P.idx (.inl k)) = e j k
    simp [e]
  · intro j
    funext k
    change e (P.idx (.inr j)) (P.idx (.inl k)) = 0
    simp [e]
  intro s a hs
  have neg := P.negative s a hs
  refine ⟨P.determinant s a hs, neg, ?_⟩
  apply add_right_cancel (b := Y.minus s)
  rw [Places.split_total, P.total, neg, ← Places.split_total X (P.erase s)]
  split <;> simp only [add_zero] <;> ac_rfl

end Langlands.Endoscopy.CoTempered
