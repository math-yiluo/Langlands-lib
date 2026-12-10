import Langlands.BaseChange.CyclicJacquetTableTensor

/-!
# The cut indices of a Jacquet table

For each positive table entry the source cut has the size of that entry and
starts after the sum of the earlier entries of the column. The target block
receives this cut at the position of the same entry in its row.
-/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables

private theorem genShape_prefix_eq {t n : ℕ} (a : Fin t → ℕ) (ha : ∑ j, a j = n)
    (k : Fin (genShape a ha).length) :
    ∑ j with j < k, (genShape a ha).size j =
      ∑ j with j < (genShapeIndex a ha k).1, a j := by
  let e := genShapeIndex a ha
  have he := genShapeIndex_strictMono a ha
  calc
    ∑ j with j < k, (genShape a ha).size j =
        ∑ j ∈ (Finset.univ.filter (fun j => j < (e k).1)).filter (fun j => 0 < a j), a j := by
      apply Finset.sum_bij (fun j _ => (e j).1)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨he hj, (e j).2⟩
      · intro j _ j' _ h
        exact e.injective (Subtype.ext h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let l := e.symm ⟨j, hj.2⟩
        have hl : e l = ⟨j, hj.2⟩ := e.apply_symm_apply _
        have hlt : (e l).1 < (e k).1 := by rw [hl]; exact hj.1
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.lt_iff_lt.mp hlt⟩,
          congrArg Subtype.val hl⟩
      · intro j _
        exact genShapeIndex_size a ha j
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · rfl
      · exact (Nat.eq_zero_of_not_pos h).symm

variable {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C)
  (i : Fin C.length) (j : Fin B.length) (ha : 0 < (tablesEquiv B C w).1 i j)

/-- The cut position in source block `j` for the positive cell `(i,j)`. -/
def tableSourceIndex : Fin (source w j).length :=
  (genShapeIndex (fun k => (tablesEquiv B C w).1 k j) ((tablesEquiv B C w).2.2 j)).symm ⟨i, ha⟩

/-- The inducing position in target block `i` for the positive cell `(i,j)`. -/
def tableTargetIndex : Fin (target w i).length :=
  (genShapeIndex ((tablesEquiv B C w).1 i) ((tablesEquiv B C w).2.1 i)).symm ⟨j, ha⟩

theorem tableSourceIndex_size :
    (source w j).size (tableSourceIndex w i j ha) = (tablesEquiv B C w).1 i j := by
  unfold tableSourceIndex source
  rw [genShapeIndex_size, Equiv.apply_symm_apply]

theorem tableTargetIndex_size :
    (target w i).size (tableTargetIndex w i j ha) = (tablesEquiv B C w).1 i j := by
  unfold tableTargetIndex target
  rw [genShapeIndex_size, Equiv.apply_symm_apply]

/-- Omitting empty cells does not change the length of the initial cut prefix. -/
theorem tableSourceIndex_prefix :
    ∑ l with l < tableSourceIndex w i j ha, (source w j).size l =
      ∑ k with k < i, (tablesEquiv B C w).1 k j := by
  unfold tableSourceIndex source
  rw [genShape_prefix_eq, Equiv.apply_symm_apply]

private theorem sourceCell_tableSourceIndex :
    sourceCell w (B.flattenBlockEquiv (source w) ⟨j, tableSourceIndex w i j ha⟩) =
      ⟨(i, j), ha⟩ := by
  unfold sourceCell
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Subtype.ext
  apply Prod.ext
  · change ((genShapeIndex _ _) ((genShapeIndex _ _).symm ⟨i, ha⟩)).1 = i
    rw [Equiv.apply_symm_apply]
  · rfl

private theorem targetCell_tableTargetIndex :
    targetCell w (C.flattenBlockEquiv (target w) ⟨i, tableTargetIndex w i j ha⟩) =
      ⟨(i, j), ha⟩ := by
  unfold targetCell
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change ((genShapeIndex _ _) ((genShapeIndex _ _).symm ⟨j, ha⟩)).1 = j
    rw [Equiv.apply_symm_apply]

/-- In the transported tensor, the target position reads the source cut at
the same cell. -/
theorem targetGrouping_tableTargetIndex :
    targetGrouping w ⟨i, tableTargetIndex w i j ha⟩ =
      B.flattenBlockEquiv (source w) ⟨j, tableSourceIndex w i j ha⟩ := by
  unfold targetGrouping
  apply (cellBlockEquiv w).injective
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply (targetCell w).injective
  rw [targetCell_cellBlockEquiv, sourceCell_tableSourceIndex, targetCell_tableTargetIndex]

/-- The size, cut prefix and transport of each positive table entry. -/
def CyclicJacquetTableCutIndicesStatement : Prop :=
  (source w j).size (tableSourceIndex w i j ha) = (tablesEquiv B C w).1 i j ∧
    (target w i).size (tableTargetIndex w i j ha) = (tablesEquiv B C w).1 i j ∧
    (∑ l with l < tableSourceIndex w i j ha, (source w j).size l) =
      (∑ k with k < i, (tablesEquiv B C w).1 k j) ∧
    targetGrouping w ⟨i, tableTargetIndex w i j ha⟩ =
      B.flattenBlockEquiv (source w) ⟨j, tableSourceIndex w i j ha⟩

theorem cyclicJacquetTableCutIndices : CyclicJacquetTableCutIndicesStatement w i j ha :=
  ⟨tableSourceIndex_size w i j ha, tableTargetIndex_size w i j ha,
    tableSourceIndex_prefix w i j ha, targetGrouping_tableTargetIndex w i j ha⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
