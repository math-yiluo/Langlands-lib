import Langlands.BaseChange.MinimalRepresentativeTables
import Langlands.Representation.Geometric.GeometricLemmaStatement
import Langlands.Representation.Geometric.StandardIntersectionsProof

/-!
# Table refinements in the geometric lemma

The columns and rows of the table of a minimal representative give the source and target
intersection refinements. A block in a refinement corresponds to a positive entry of the table.
-/

open scoped BigOperators

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables

noncomputable section

universe u

variable {n : ℕ} {B C : BlockShape n}

/-- In the source block `j`, retain the nonzero entries of column `j`. -/
def source (w : MinimalRepresentatives B C) : BlockRefinement B :=
  fun j => genShape (fun i => (tablesEquiv B C w).1 i j) ((tablesEquiv B C w).2.2 j)

/-- In the target block `i`, retain the nonzero entries of row `i`. -/
def target (w : MinimalRepresentatives B C) : BlockRefinement C :=
  fun i => genShape ((tablesEquiv B C w).1 i) ((tablesEquiv B C w).2.1 i)

theorem blockIndex_genShape_le_iff {t : ℕ} (v : Fin t → ℕ) (hv : ∑ i, v i = n)
    (a b : Fin n) :
    blockIndex (genShape v hv) a ≤ blockIndex (genShape v hv) b ↔
      stepIndex v hv a ≤ stepIndex v hv b := by
  by_cases hab : a ≤ b
  · exact iff_of_true (blockIndex_monotone _ hab) (stepIndex_monotone _ _ hab)
  · have hba := (le_of_not_ge hab : b ≤ a)
    calc
      _ ↔ blockIndex (genShape v hv) a = blockIndex (genShape v hv) b :=
        ⟨fun h => le_antisymm h (blockIndex_monotone _ hba), le_of_eq⟩
      _ ↔ stepIndex v hv a = stepIndex v hv b := blockIndex_genShape_eq_iff _ _ _ _
      _ ↔ _ := ⟨le_of_eq, fun h => le_antisymm h (stepIndex_monotone _ _ hba)⟩

theorem source_comparison (w : MinimalRepresentatives B C) (j : Fin B.length)
    (a b : Fin (B.size j)) :
    blockIndex (source w j) a ≤ blockIndex (source w j) b ↔
      blockIndex C (w.1 (B.index j a)) ≤ blockIndex C (w.1 (B.index j b)) := by
  refine (blockIndex_genShape_le_iff (fun i => blockTable B C w.1 i j)
    (sum_blockTable_col B C w.1 j) a b).trans ?_
  rw [← congrFun (blockIndex_eq_stepIndex w.2 j) a, ← congrFun (blockIndex_eq_stepIndex w.2 j) b]

private def cellInCoordinates (w : Equiv.Perm (Fin n)) (i : Fin C.length) (j : Fin B.length) :
    {a : Fin (B.size j) // blockIndex C (w (B.index j a)) = i} ≃
      {x : Fin n // blockIndex B x = j ∧ blockIndex C (w x) = i} := by
  refine Equiv.ofBijective (fun a => ⟨B.index j a, blockIndex_index B j a, a.2⟩) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext ((B.index j).injective (congrArg Subtype.val h))
  · rintro ⟨x, hj, hi⟩
    obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective x
    change blockIndex B (B.index k a) = j at hj
    rw [blockIndex_index] at hj
    subst k
    exact ⟨⟨a, hi⟩, rfl⟩

/-- Inverting a permutation interchanges the row and column of each cell. -/
theorem blockTable_symm (w : Equiv.Perm (Fin n)) (i : Fin C.length) (j : Fin B.length) :
    blockTable C B w.symm j i = blockTable B C w i j := by
  let e : {x : Fin n // blockIndex C x = i ∧ blockIndex B (w.symm x) = j} ≃
      {x : Fin n // blockIndex B x = j ∧ blockIndex C (w x) = i} :=
    { toFun := fun x => ⟨w.symm x, x.2.2, by simpa only [w.apply_symm_apply] using x.2.1⟩
      invFun := fun x => ⟨w x, x.2.2, by simpa only [w.symm_apply_apply] using x.2.1⟩
      left_inv := fun x => Subtype.ext (w.apply_symm_apply x)
      right_inv := fun x => Subtype.ext (w.symm_apply_apply x) }
  simpa only [Fintype.card_subtype, blockTable] using
    Fintype.card_congr (((cellInCoordinates w.symm j i).trans e).trans
      (cellInCoordinates w i j).symm)

theorem target_comparison (w : MinimalRepresentatives B C) (i : Fin C.length)
    (a b : Fin (C.size i)) :
    blockIndex (target w i) a ≤ blockIndex (target w i) b ↔
      blockIndex B (w.1.symm (C.index i a)) ≤ blockIndex B (w.1.symm (C.index i b)) := by
  let w' : MinimalRepresentatives C B := ⟨w.1.symm, w.2.2, w.2.1⟩
  have h : source w' i = target w i := by
    unfold source target
    congr 1
    funext j
    exact blockTable_symm w.1 i j
  rw [← h]
  exact source_comparison w' i a b

section PositiveParts

variable {t : ℕ} (v : Fin t → ℕ) (hv : ∑ i, v i = n)

theorem genShape_size_at_coordinate (a : Fin n) :
    (genShape v hv).size (blockIndex (genShape v hv) a) = v (stepIndex v hv a) := by
  rw [← card_blockIndex_eq, ← card_stepIndex_eq v hv (stepIndex v hv a)]
  congr 1
  ext x
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    blockIndex_genShape_eq_iff v hv x a

private def genShapeFirstCoordinate (i : Fin (genShape v hv).length) : Fin n :=
  (genShape v hv).index i ⟨0, (genShape v hv).positive i⟩

private theorem blockIndex_genShapeFirstCoordinate (i : Fin (genShape v hv).length) :
    blockIndex (genShape v hv) (genShapeFirstCoordinate v hv i) = i :=
  blockIndex_index _ _ _

private theorem genShape_stepIndex_firstCoordinate (a : Fin n) :
    stepIndex v hv (genShapeFirstCoordinate v hv (blockIndex (genShape v hv) a)) =
      stepIndex v hv a :=
  (blockIndex_genShape_eq_iff _ _ _ _).mp (blockIndex_genShapeFirstCoordinate v hv _)

/-- Match each block of the shape with the positive segment from which it was formed. -/
def genShapeIndex : Fin (genShape v hv).length ≃ {i : Fin t // 0 < v i} := by
  let f (i : Fin (genShape v hv).length) : {i : Fin t // 0 < v i} :=
    ⟨stepIndex v hv (genShapeFirstCoordinate v hv i), by
      rw [← genShape_size_at_coordinate v hv (genShapeFirstCoordinate v hv i),
        blockIndex_genShapeFirstCoordinate]
      exact (genShape v hv).positive i⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hstep := congrArg Subtype.val h
    have hb := (blockIndex_genShape_eq_iff v hv _ _).mpr hstep
    simpa only [blockIndex_genShapeFirstCoordinate] using hb
  · rintro ⟨i, hi⟩
    have hcard : 0 < (Finset.univ.filter fun a : Fin n => stepIndex v hv a = i).card := by
      rwa [card_stepIndex_eq]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨blockIndex (genShape v hv) a,
      Subtype.ext ((genShape_stepIndex_firstCoordinate v hv a).trans ha)⟩

theorem genShapeIndex_blockIndex (a : Fin n) :
    (genShapeIndex v hv (blockIndex (genShape v hv) a)).1 = stepIndex v hv a :=
  genShape_stepIndex_firstCoordinate v hv a

theorem genShapeIndex_size (i : Fin (genShape v hv).length) :
    (genShape v hv).size i = v (genShapeIndex v hv i).1 := by
  change _ = v (stepIndex v hv (genShapeFirstCoordinate v hv i))
  simpa only [blockIndex_genShapeFirstCoordinate] using
    genShape_size_at_coordinate v hv (genShapeFirstCoordinate v hv i)

theorem genShapeIndex_strictMono :
    StrictMono (fun i => (genShapeIndex v hv i).1) := by
  intro i j hij
  change stepIndex v hv (genShapeFirstCoordinate v hv i) <
    stepIndex v hv (genShapeFirstCoordinate v hv j)
  rw [← not_le, ← blockIndex_genShape_le_iff, blockIndex_genShapeFirstCoordinate,
    blockIndex_genShapeFirstCoordinate]
  exact not_le.mpr hij

end PositiveParts

/-- The two actual standard intersections attached to a table are its column and row
refinements. -/
def CyclicJacquetTableRefinementStatement : Prop :=
  ∀ (F : Type u) [CommRing F] {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C),
    IsIntersectionRefinement (F := F) B C w.1 (source w) ∧
      IsIntersectionRefinement (F := F) C B w.1⁻¹ (target w)

theorem cyclicJacquetTableRefinement : CyclicJacquetTableRefinementStatement.{u} := by
  intro F _ n B C w
  exact ⟨standardIntersections_of_comparisons F B C w.1 (source w) (source_comparison w),
    standardIntersections_of_comparisons F C B w.1⁻¹ (target w) (target_comparison w)⟩

end

end Langlands.BaseChange.CyclicJacquetTableRefinement
