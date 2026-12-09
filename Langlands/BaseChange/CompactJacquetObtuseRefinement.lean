import Langlands.AllField.Group.GL.UnramifiedCharacter
import Langlands.BaseChange.CompactJacquetSlopeOrders
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Geometric.BlockShapeCutIndex
import Langlands.Representation.Geometric.FlattenedLevi

/-! # The obtuse chamber inequalities at retained cuts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric
open scoped BigOperators

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

local notation "C" => B.flatten S
local notation "e" => B.flattenBlockEquiv S
set_option quotPrecheck false in
local notation "outer" => fun m => (flattenedLeviEquivContinuous F B S m).val
local notation "T" => LocalFieldData.ofInstances F

private theorem coarseBlockOrder (m : (C).Levi F) (i : Fin B.length) :
    compactJacquetBlockOrders B (outer m) i =
      ∑ j : Fin (S i).length, compactJacquetBlockOrders C m (e ⟨i, j⟩) := by
  let z := flattenedLeviProductEquiv F B S m i
  change (T).ord (determinant ((S i).leviEmbedding F z) : F) = _
  rw [← (S i).leviInParabolic_val F z,
    determinant_blockParabolic (S i), (S i).leviProjection_section F z]
  let order := (T).ordUnits
  change Multiplicative.toAdd (order (∏ j, determinant (z j))) = _
  rw [map_prod, toAdd_prod]
  apply Finset.sum_congr rfl
  intro j _
  change (T).ord (determinant (flattenedLeviProductEquiv F B S m i j) : F) = _
  rw [flattenedLeviProductEquiv_apply]
  congr 2
  apply Units.ext
  exact Matrix.det_submatrix_equiv_self _ _

private theorem sum_refinement_filter (a : Fin (C).length → ℚ) (P : Fin B.length → Prop)
    [DecidablePred P] :
    (∑ i ∈ Finset.univ.filter P, ∑ j : Fin (S i).length, a (e ⟨i, j⟩)) =
      ∑ k ∈ Finset.univ.filter (fun k => P ((e).symm k).1), a k := by
  rw [Finset.sum_sigma']
  exact Finset.sum_equiv e (by
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Equiv.symm_apply_apply]
    exact fun _ => trivial) (fun _ _ => rfl)

private theorem slopeMean_refinement (m : (C).Levi F) :
    compactJacquetSlopeMean B (compactJacquetBlockOrders B (outer m)) =
      compactJacquetSlopeMean C (compactJacquetBlockOrders C m) := by
  unfold compactJacquetSlopeMean
  simp_rw [coarseBlockOrder, Int.cast_sum]
  congr 1
  simpa only [Finset.filter_true_of_mem (fun _ _ => trivial)] using
    sum_refinement_filter B S (fun k => (compactJacquetBlockOrders C m k : ℚ)) (fun _ => True)

private theorem coarseWeightedSlope (m : (C).Levi F) (i : Fin B.length) :
    (B.size i : ℚ) * compactJacquetCenteredSlope B (compactJacquetBlockOrders B (outer m)) i =
      ∑ j : Fin (S i).length, ((C).size (e ⟨i, j⟩) : ℚ) *
        compactJacquetCenteredSlope C (compactJacquetBlockOrders C m) (e ⟨i, j⟩) := by
  simp_rw [blockSize_mul_compactJacquetCenteredSlope, slopeMean_refinement B S,
    coarseBlockOrder B S m i, Int.cast_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    B.flatten_size_flattenBlockEquiv, ← Nat.cast_sum, (S i).sum_eq]

private theorem prefix_refinement (m : (C).Levi F)
    (j : Fin (B.length - 1)) (k : Fin ((C).length - 1))
    (hcut : B.cutCoordinate j = (C).cutCoordinate k) :
    slopePartialSum (fun i => (B.size i : ℚ) *
      compactJacquetCenteredSlope B (compactJacquetBlockOrders B (outer m)) i) (j.val + 1) =
    slopePartialSum (fun l => ((C).size l : ℚ) *
      compactJacquetCenteredSlope C (compactJacquetBlockOrders C m) l) (k.val + 1) := by
  unfold slopePartialSum
  simp_rw [coarseWeightedSlope B S m]
  let a' := fun l => ((C).size l : ℚ) *
    compactJacquetCenteredSlope C (compactJacquetBlockOrders C m) l
  rw [sum_refinement_filter B S a' (fun i => i.val < j.val + 1)]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let a := (C).index l ⟨0, (C).positive l⟩
  have hl : blockIndex C a = l := blockIndex_index C _ _
  have hb : blockIndex B a = ((e).symm l).1 := by
    change blockIndex B ((C).index l _) = _
    rw [B.flatten_index, blockIndex_index]
  rw [Nat.lt_succ_iff, Nat.lt_succ_iff]
  change ((e).symm l).1 ≤ B.cutLeftBlock j ↔ l ≤ (C).cutLeftBlock k
  rw [← hb, ← hl, B.blockIndex_le_cutLeftBlock_iff, (C).blockIndex_le_cutLeftBlock_iff, hcut]

/-- The coarse obtuse tests are the fine weighted prefix tests at the retained cuts. -/
def CompactJacquetObtuseRefinementStatement : Prop :=
  ∀ m : (C).Levi F, outer m ∈ compactJacquetObtuseSet B ↔
    ∀ k : Fin ((C).length - 1), (C).cutCoordinate k ∈ B.cuts →
      0 < slopePartialSum (fun l => ((C).size l : ℚ) *
        compactJacquetCenteredSlope C (compactJacquetBlockOrders C m) l) (k.val + 1)

theorem compactJacquetObtuseRefinement : CompactJacquetObtuseRefinementStatement (F := F) B S := by
  intro m
  change (∀ t : ℕ, 0 < t → t < B.length →
    0 < slopePartialSum (fun i => (B.size i : ℚ) *
      compactJacquetCenteredSlope B (compactJacquetBlockOrders B (outer m)) i) t) ↔ _
  constructor
  · intro hm k hk
    let j := B.cutBlockEquiv.symm ⟨(C).cutCoordinate k, hk⟩
    have hcut : B.cutCoordinate j = (C).cutCoordinate k :=
      congrArg Subtype.val (B.cutBlockEquiv.apply_symm_apply ⟨(C).cutCoordinate k, hk⟩)
    rw [← prefix_refinement B S m j k hcut]
    exact hm (j.val + 1) (by omega) (by have := j.isLt; omega)
  · intro hm t ht hB
    let j : Fin (B.length - 1) := ⟨t - 1, by omega⟩
    have ht' : t = j.val + 1 := by dsimp [j]; omega
    have hj := B.cutCoordinate_mem j
    let k := (C).cutBlockEquiv.symm ⟨B.cutCoordinate j, Aubert.cuts_subset_flatten B S hj⟩
    have hcut : B.cutCoordinate j = (C).cutCoordinate k :=
      (congrArg Subtype.val ((C).cutBlockEquiv.apply_symm_apply
        ⟨B.cutCoordinate j, Aubert.cuts_subset_flatten B S hj⟩)).symm
    rw [ht', prefix_refinement B S m j k hcut]
    exact hm k (hcut ▸ hj)

end Langlands.BaseChange
