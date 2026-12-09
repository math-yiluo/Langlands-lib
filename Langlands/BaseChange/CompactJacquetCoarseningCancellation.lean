import Langlands.BaseChange.CompactJacquetChamberCancellation
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Geometric.BlockShapeCutIndex

/-! # Cancellation of the compact Jacquet chamber tests over coarsenings -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear
open scoped BigOperators

variable {n : ℕ} (C : BlockShape n)

/-- The ordinary descending tests at removed cuts and the obtuse prefix tests
at retained cuts, using the slopes and weights of the fine blocks. -/
def compactJacquetCoarseningCondition (B : BlockShape n) (w x : Fin C.length → ℚ) : Prop :=
  (∀ k : Fin (C.length - 1), C.cutCoordinate k ∉ B.cuts →
    x (C.cutRightBlock k) < x (C.cutLeftBlock k)) ∧
  (∀ k : Fin (C.length - 1), C.cutCoordinate k ∈ B.cuts →
    0 < slopePartialSum (fun j => w j * x j) (k.val + 1))

private def cutsIn (t : Finset (Fin (n - 1))) :
    {s : Finset (Fin (n - 1)) // s ⊆ t} ≃ Finset ↥t where
  toFun s := s.val.subtype (· ∈ t)
  invFun u := ⟨u.map (Function.Embedding.subtype (· ∈ t)),
    fun _ hu => u.property_of_mem_map_subtype hu⟩
  left_inv s := Subtype.ext (Finset.subtype_map_of_mem s.property)
  right_inv u := by ext a; simp

private def coarseningEquiv :
    {B : BlockShape n // B.cuts ⊆ C.cuts} ≃ Finset (Fin (C.length - 1)) :=
  (Equiv.subtypeEquiv (BlockShape.cutEquiv n) (fun _ => Iff.rfl)).trans
    ((cutsIn C.cuts).trans (Equiv.finsetCongr C.cutBlockEquiv.symm))

private theorem mem_coarseningEquiv (B : {B : BlockShape n // B.cuts ⊆ C.cuts})
    (k : Fin (C.length - 1)) :
    k ∈ coarseningEquiv C B ↔ C.cutCoordinate k ∈ B.val.cuts := by
  change k ∈ (B.val.cuts.subtype (· ∈ C.cuts)).map C.cutBlockEquiv.symm.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_subtype]
  rfl

private theorem card_coarseningEquiv (B : {B : BlockShape n // B.cuts ⊆ C.cuts}) :
    (coarseningEquiv C B).card = B.val.cuts.card := by
  change ((B.val.cuts.subtype (· ∈ C.cuts)).map C.cutBlockEquiv.symm.toEmbedding).card = _
  rw [Finset.card_map, ← Finset.card_map (Function.Embedding.subtype (· ∈ C.cuts)),
    Finset.subtype_map_of_mem B.property]

private theorem prod_ite_eq {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : ℤ) else 0) = if ∀ i ∈ s, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ s, P i
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun i hi => ite_eq_left (h i hi))
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hP⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hP)

private theorem signed_indicator_product (P Q : Prop) [Decidable P] [Decidable Q]
    [Decidable (P ∧ Q)] (c : ℤ) :
    (if P ∧ Q then c else 0) = c * (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem indexed_chamberSum {r : ℕ} (hr : 0 < r) (w x : Fin r → ℚ)
    (hw : ∀ i, 0 < w i) (hx : ∑ i, w i * x i = 0) :
    (∑ s : Finset (Fin (r - 1)),
      if (∀ k : Fin (r - 1), k ∉ s → x ⟨k.val + 1, by have := k.isLt; omega⟩ <
            x ⟨k.val, by have := k.isLt; omega⟩) ∧
          (∀ k : Fin (r - 1), k ∈ s → 0 < slopePartialSum (fun i => w i * x i) (k.val + 1))
      then (-1 : ℤ) ^ s.card else 0) = if r - 1 = 0 then 1 else 0 := by
  classical
  cases r with
  | zero => omega
  | succ r =>
    change _ = if r = 0 then 1 else 0
    rw [← compactJacquetChamberSum_eq w x hw hx, compactJacquetChamberSum, Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro s _
    rw [prod_ite_eq, prod_ite_eq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact @signed_indicator_product _ _ _ (Finset.decidableDforallFinset (s := s)) _ _

variable {r : ℕ}

open scoped Classical in
/-- With positive block weights and centered slopes, the signed chamber tests
sum to zero on proper fine shapes and give one on the shape with no cuts. -/
def CompactJacquetCoarseningCancellationStatement : Prop :=
  letI : Fintype (BlockShape (r + 1)) := Fintype.ofFinite _
  ∀ (D : BlockShape (r + 1)) (w x : Fin D.length → ℚ),
    (∀ i, 0 < w i) → (∑ i, w i * x i = 0) →
    (∑ B : {B : BlockShape (r + 1) // B.cuts ⊆ D.cuts},
      if compactJacquetCoarseningCondition D B.val w x then (-1 : ℤ) ^ B.val.cuts.card else 0) =
        if D.cuts = ∅ then 1 else 0

theorem compactJacquetCoarseningCancellation : CompactJacquetCoarseningCancellationStatement (r := r) := by
  classical
  let : Fintype (BlockShape (r + 1)) := Fintype.ofFinite _
  intro D w x hw hx
  let E := coarseningEquiv D
  have hlen : 0 < D.length := by
    by_contra h
    have hzero : D.length = 0 := by omega
    have : IsEmpty (Fin D.length) := hzero ▸ Fin.isEmpty
    simpa using D.sum_eq
  have hD : D.cuts = ∅ ↔ D.length - 1 = 0 := by rw [← D.cuts_card, Finset.card_eq_zero]
  rw [if_congr hD rfl rfl]
  refine Eq.trans (Fintype.sum_equiv E _ _ ?_) (indexed_chamberSum hlen w x hw hx)
  intro B
  have hch : compactJacquetCoarseningCondition D B.val w x ↔
      (∀ k : Fin (D.length - 1), k ∉ E B → x (D.cutRightBlock k) < x (D.cutLeftBlock k)) ∧
      (∀ k : Fin (D.length - 1), k ∈ E B → 0 < slopePartialSum (fun i => w i * x i) (k.val + 1)) := by
    simp only [compactJacquetCoarseningCondition, E, mem_coarseningEquiv]
  exact if_congr hch (congrArg (fun k : ℕ => (-1 : ℤ) ^ k) (card_coarseningEquiv D B).symm) rfl

end Langlands.BaseChange
