import Langlands.BaseChange.CyclicJacquetTableRefinement
import Langlands.BaseChange.ParahoricOrderSliceLeviBlocks

/-! # Scaling the tables in the prescribed-slope trace -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric MinimalRepresentativeTables RotationCosetTables
  CyclicJacquetTableRefinement

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

private theorem genShape_mul {t n : ℕ} (a : Fin t → ℕ) (ha : ∑ j, a j = n)
    {r : ℕ} (hr : 0 < r) (hra : ∑ j, r * a j = r * n) :
    genShape (fun j => r * a j) hra = scaleShape (genShape a ha) r (r * n) rfl hr := by
  let positiveEquiv : {i : Fin t // 0 < a i} ≃ {i : Fin t // 0 < r * a i} :=
    Equiv.subtypeEquivRight fun i => (Nat.mul_pos_iff_of_pos_left hr).symm
  let indices := ((genShapeIndex a ha).trans positiveEquiv).trans
    (genShapeIndex (fun j => r * a j) hra).symm
  have hlen : (genShape (fun j => r * a j) hra).length = (genShape a ha).length := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr indices).symm
  have hindex (i : Fin (genShape a ha).length) :
      (genShapeIndex (fun j => r * a j) hra (indices i)).val = (genShapeIndex a ha i).val := by
    change Subtype.val ((genShapeIndex _ hra) ((genShapeIndex _ hra).symm
      (positiveEquiv (genShapeIndex a ha i)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hmono : StrictMono (fun i => (finCongr hlen) (indices i)) := by
    intro i j hij
    change indices i < indices j
    apply (genShapeIndex_strictMono (hv := hra)).lt_iff_lt.mp
    rw [hindex, hindex]
    exact genShapeIndex_strictMono a ha hij
  refine BlockShape.ext_of_size hlen fun i => ?_
  have hi : indices (finCongr hlen i) = i := by
    apply (finCongr hlen).injective
    exact hmono.apply_eq
  change (genShape _ hra).size i = r * (genShape a ha).size (finCongr hlen i)
  rw [genShapeIndex_size, genShapeIndex_size, ← hindex (finCongr hlen i), hi]

private theorem orderSliceBlockShape_eq_genShape {m : ℕ} {B C : BlockShape (m + 1)}
    (w : MinimalRepresentatives B C) (i : Fin B.length) :
    parahoricOrderSliceBlockShape B C w i =
      genShape (fun j => (tablesEquiv B C w).1 j i) ((tablesEquiv B C w).2.2 i) := by
  change ChainCosetCompression.levelShape
    (fun a => DiagonalChainCoset.compositionJumps C (w.val (B.index i a))) = _
  rw [restrictedJumps_eq_stepJumps w.2 i]
  rfl

private theorem orderSliceBlockShape_dvd_iff {m : ℕ} {B C : BlockShape (m + 1)}
    (w : MinimalRepresentatives B C) (r : ℕ) :
    (∀ i j, r ∣ (parahoricOrderSliceBlockShape B C w i).size j) ↔
      ∀ j i, r ∣ (tablesEquiv B C w).1 j i := by
  rw [forall_comm (α := Fin C.length) (β := Fin B.length)]
  refine forall_congr' fun i => ?_
  rw [orderSliceBlockShape_eq_genShape]
  let column (j : Fin C.length) := (tablesEquiv B C w).1 j i
  let total : ∑ j, column j = B.size i := (tablesEquiv B C w).2.2 i
  constructor
  · intro h j
    change r ∣ column j
    by_cases hj : column j = 0
    · rw [hj]
      exact dvd_zero r
    · let j' := (genShapeIndex column total).symm ⟨j, Nat.pos_of_ne_zero hj⟩
      have h' := h j'
      rw [genShapeIndex_size, Equiv.apply_symm_apply] at h'
      exact h'
  · intro h j
    rw [genShapeIndex_size]
    exact h _

private def orderSliceTablesScale {n N r : ℕ} (h : r * n = N) (hr : 0 < r)
    (B C : BlockShape n) :
    Tables C B ≃
      {a : Tables (scaleShape C r N h hr) (scaleShape B r N h hr) // ∀ j i, r ∣ a.1 j i} where
  toFun a := ⟨⟨fun j i => r * a.1 j i, fun j => by
    change (∑ i, r * a.1 j i) = r * C.size j
    rw [← Finset.mul_sum, a.2.1], fun i => by
    change (∑ j, r * a.1 j i) = r * B.size i
    rw [← Finset.mul_sum, a.2.2]⟩, fun _ _ => dvd_mul_right _ _⟩
  invFun a :=
    have hdiv (j : Fin C.length) (i : Fin B.length) :
        r * (a.1.1 j i / r) = a.1.1 j i := Nat.mul_div_cancel' (a.2 j i)
    ⟨fun j i => a.1.1 j i / r, fun j => by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hdiv j i)]
      exact a.1.2.1 j, fun i => by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hdiv j i)]
      exact a.1.2.2 i⟩
  left_inv a := by
    apply Subtype.ext
    funext j i
    exact Nat.mul_div_cancel_left _ hr
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext j i
    exact Nat.mul_div_cancel' (a.2 j i)

/-- Multiply every entry of the table by `r` to obtain the representatives
with divisible restricted block sizes. -/
def orderSliceRepresentativesScale {m n r : ℕ} (h : r * (n + 1) = m + 1) (hr : 0 < r)
    (B C : BlockShape (n + 1)) :
    let B' := scaleShape B r (m + 1) h hr
    let C' := scaleShape C r (m + 1) h hr
    MinimalRepresentatives B C ≃ {w : MinimalRepresentatives B' C' //
      ∀ i j, r ∣ (parahoricOrderSliceBlockShape B' C' w i).size j} :=
  ((tablesEquiv B C).trans (orderSliceTablesScale h hr B C)).trans
    ((tablesEquiv (scaleShape B r (m + 1) h hr) (scaleShape C r (m + 1) h hr)).subtypeEquiv
      (fun w => orderSliceBlockShape_dvd_iff w r)).symm

/-- The correspondence of minimal representatives scales every restricted
order shape by the same factor. -/
def CyclicInducedSlopeTableScalingStatement : Prop :=
  ∀ {m n r : ℕ} (h : r * (n + 1) = m + 1) (hr : 0 < r)
    (B C : BlockShape (n + 1)) (w : MinimalRepresentatives B C) (i : Fin B.length),
    let B' := scaleShape B r (m + 1) h hr
    let C' := scaleShape C r (m + 1) h hr
    parahoricOrderSliceBlockShape B' C' (orderSliceRepresentativesScale h hr B C w).val i =
      scaleShape (parahoricOrderSliceBlockShape B C w i) r (B'.size i) rfl hr

theorem cyclicInducedSlopeTableScaling : CyclicInducedSlopeTableScalingStatement := by
  intro m n r h hr B C w i
  let B' := scaleShape B r (m + 1) h hr
  let C' := scaleShape C r (m + 1) h hr
  let w' := (orderSliceRepresentativesScale h hr B C w).val
  change parahoricOrderSliceBlockShape B' C' w' i = _
  have htable : tablesEquiv B' C' w' = (orderSliceTablesScale h hr B C (tablesEquiv B C w)).val := by
    let e := (tablesEquiv B' C').subtypeEquiv
      (p := fun w => ∀ i j, r ∣ (parahoricOrderSliceBlockShape B' C' w i).size j)
      (q := fun a => ∀ j i, r ∣ a.1 j i) (fun w => orderSliceBlockShape_dvd_iff w r)
    exact congrArg Subtype.val
      (e.apply_symm_apply (orderSliceTablesScale h hr B C (tablesEquiv B C w)))
  rw [orderSliceBlockShape_eq_genShape w' i, orderSliceBlockShape_eq_genShape w i]
  let column (j : Fin C.length) := (tablesEquiv B C w).1 j i
  have hcolumn : (fun j => (tablesEquiv B' C' w').1 j i) = fun j => r * column j := by
    rw [htable]
    rfl
  have hrcolumn : (∑ j, r * column j) = B'.size i := by
    rw [← Finset.mul_sum, show ∑ j, column j = B.size i from (tablesEquiv B C w).2.2 i]
  rw [genShape_congr hcolumn _ hrcolumn]
  exact genShape_mul column ((tablesEquiv B C w).2.2 i) hr _

end Langlands.BaseChange
