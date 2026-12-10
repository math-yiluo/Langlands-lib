import Langlands.BaseChange.CyclicJacquetTableRefinement
import Langlands.Representation.Geometric.FlattenedIntersectionTransport
import Langlands.Representation.CuspidalSupport.MinimalWeylTransportProof
import Langlands.Group.GL.RankReindex

/-!
# Intersection conjugation in table coordinates

The two flattened intersection Levis have one factor for each nonempty cell. Conjugation
identifies the matrices in the corresponding factors by the increasing coordinate numbering.
-/

open scoped BigOperators

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CuspidalSupport

noncomputable section

universe u

variable {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C)

/-- The cells of the double-coset table with positive rank, with the target index first. -/
abbrev PositiveCells :=
  {c : Fin C.length × Fin B.length // 0 < (tablesEquiv B C w).1 c.1 c.2}

private def columnIndex (j : Fin B.length) :
    Fin (source w j).length ≃ {i : Fin C.length // 0 < (tablesEquiv B C w).1 i j} :=
  genShapeIndex (fun i => (tablesEquiv B C w).1 i j) ((tablesEquiv B C w).2.2 j)

private def rowIndex (i : Fin C.length) :
    Fin (target w i).length ≃ {j : Fin B.length // 0 < (tablesEquiv B C w).1 i j} :=
  genShapeIndex ((tablesEquiv B C w).1 i) ((tablesEquiv B C w).2.1 i)

private def nestedSourceCell :
    ((j : Fin B.length) × Fin (source w j).length) ≃ PositiveCells w where
  toFun x := ⟨((columnIndex w x.1 x.2).1, x.1), (columnIndex w x.1 x.2).2⟩
  invFun c := ⟨c.1.2, (columnIndex w c.1.2).symm ⟨c.1.1, c.2⟩⟩
  left_inv := fun ⟨j, k⟩ =>
    congrArg (Sigma.mk j) ((columnIndex w j).symm_apply_apply k)
  right_inv := fun ⟨⟨i, j⟩, h⟩ => Subtype.ext
    (congrArg (fun q => (q.1, j)) ((columnIndex w j).apply_symm_apply ⟨i, h⟩))

private def nestedTargetCell :
    ((i : Fin C.length) × Fin (target w i).length) ≃ PositiveCells w where
  toFun x := ⟨(x.1, (rowIndex w x.1 x.2).1), (rowIndex w x.1 x.2).2⟩
  invFun c := ⟨c.1.1, (rowIndex w c.1.1).symm ⟨c.1.2, c.2⟩⟩
  left_inv := fun ⟨i, k⟩ => congrArg (Sigma.mk i) ((rowIndex w i).symm_apply_apply k)
  right_inv := fun ⟨⟨i, j⟩, h⟩ => Subtype.ext
    (congrArg (fun q => (i, q.1)) ((rowIndex w i).apply_symm_apply ⟨j, h⟩))

/-- The cell labelling of the flattened source Levi. -/
def sourceCell : Fin (B.flatten (source w)).length ≃ PositiveCells w :=
  (B.flattenBlockEquiv (source w)).symm.trans (nestedSourceCell w)

/-- The cell labelling of the flattened target Levi. -/
def targetCell : Fin (C.flatten (target w)).length ≃ PositiveCells w :=
  (C.flattenBlockEquiv (target w)).symm.trans (nestedTargetCell w)

theorem sourceCell_size (k : Fin (B.flatten (source w)).length) :
    (B.flatten (source w)).size k =
      (tablesEquiv B C w).1 (sourceCell w k).1.1 (sourceCell w k).1.2 := by
  obtain ⟨⟨j, l⟩, rfl⟩ := (B.flattenBlockEquiv (source w)).surjective k
  rw [B.flatten_size_flattenBlockEquiv, sourceCell, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact genShapeIndex_size _ _ l

theorem targetCell_size (k : Fin (C.flatten (target w)).length) :
    (C.flatten (target w)).size k =
      (tablesEquiv B C w).1 (targetCell w k).1.1 (targetCell w k).1.2 := by
  obtain ⟨⟨i, l⟩, rfl⟩ := (C.flattenBlockEquiv (target w)).surjective k
  rw [C.flatten_size_flattenBlockEquiv, targetCell, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact genShapeIndex_size _ _ l

private theorem flatten_blockIndex (D : BlockShape n) (Q : BlockRefinement D)
    (j : Fin D.length) (a : Fin (D.size j)) :
    blockIndex (D.flatten Q) (D.index j a) =
      D.flattenBlockEquiv Q ⟨j, blockIndex (Q j) a⟩ := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (Q j).indexEquiv.surjective a
  change blockIndex (D.flatten Q) (D.index j ((Q j).index k b)) =
    D.flattenBlockEquiv Q ⟨j, blockIndex (Q j) ((Q j).index k b)⟩
  rw [blockIndex_index, D.index_index_eq_flatten Q ⟨j, k⟩ b, blockIndex_index]

private theorem columnIndex_at (j : Fin B.length) (a : Fin (B.size j)) :
    (columnIndex w j (blockIndex (source w j) a)).1 = blockIndex C (w.1 (B.index j a)) :=
  (genShapeIndex_blockIndex _ _ a).trans ((congrFun (blockIndex_eq_stepIndex w.2 j) a).symm)

private theorem stepIndex_congr {t N : ℕ} {v v' : Fin t → ℕ} (h : v = v')
    (hv : ∑ i, v i = N) (hv' : ∑ i, v' i = N) : stepIndex v hv = stepIndex v' hv' := by
  subst v'
  rfl

private theorem rowIndex_at (i : Fin C.length) (a : Fin (C.size i)) :
    (rowIndex w i (blockIndex (target w i) a)).1 = blockIndex B (w.1.symm (C.index i a)) := by
  have h : (tablesEquiv B C w).1 i = fun j => blockTable C B w.1.symm j i :=
    funext fun j => (blockTable_symm w.1 i j).symm
  have hw : IsMinimalRepresentative C B w.1.symm := ⟨w.2.2, w.2.1⟩
  exact (genShapeIndex_blockIndex _ _ a).trans
    ((congrFun (stepIndex_congr h _ (sum_blockTable_col C B w.1.symm i)) a).trans
      ((congrFun (blockIndex_eq_stepIndex hw i) a).symm))

theorem sourceCell_at (x : Fin n) :
    (sourceCell w (blockIndex (B.flatten (source w)) x)).1 =
      (blockIndex C (w.1 x), blockIndex B x) := by
  obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective x
  change (sourceCell w (blockIndex _ (B.index j a))).1 =
    (blockIndex C (w.1 (B.index j a)), blockIndex B (B.index j a))
  rw [flatten_blockIndex, blockIndex_index, sourceCell, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg (fun i => (i, j)) (columnIndex_at w j a)

theorem targetCell_at (x : Fin n) :
    (targetCell w (blockIndex (C.flatten (target w)) x)).1 =
      (blockIndex C x, blockIndex B (w.1.symm x)) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := C.indexEquiv.surjective x
  change (targetCell w (blockIndex _ (C.index i a))).1 =
    (blockIndex C (C.index i a), blockIndex B (w.1.symm (C.index i a)))
  rw [flatten_blockIndex, blockIndex_index, targetCell, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg (fun j => (i, j)) (rowIndex_at w i a)

/-- Identify the source and target factors labelled by the same table cell. -/
def cellBlockEquiv : Fin (B.flatten (source w)).length ≃ Fin (C.flatten (target w)).length :=
  (sourceCell w).trans (targetCell w).symm

theorem targetCell_cellBlockEquiv (k : Fin (B.flatten (source w)).length) :
    targetCell w (cellBlockEquiv w k) = sourceCell w k :=
  (targetCell w).apply_symm_apply _

theorem cellBlockEquiv_size (k : Fin (B.flatten (source w)).length) :
    (B.flatten (source w)).size k = (C.flatten (target w)).size (cellBlockEquiv w k) := by
  rw [sourceCell_size, targetCell_size, targetCell_cellBlockEquiv]

theorem blockMap_eq_cellBlockEquiv (F : Type u) [Field F]
    (hw : ConjugatesLevi (F := F) (B.flatten (source w)) (C.flatten (target w)) w.1)
    (k : Fin (B.flatten (source w)).length) :
    blockMap (B.flatten (source w)) (C.flatten (target w)) w.1 k = cellBlockEquiv w k := by
  let x := (B.flatten (source w)).index k ⟨0, (B.flatten (source w)).positive k⟩
  have hx : blockIndex (B.flatten (source w)) x = k := blockIndex_index _ _ _
  have h := blockIndex_apply_eq_blockMap hw x
  rw [hx] at h
  apply (targetCell w).injective
  rw [targetCell_cellBlockEquiv, ← h, ← hx]
  apply Subtype.ext
  rw [targetCell_at, sourceCell_at, Equiv.symm_apply_apply]

private theorem strictMono_on_flatten_blocks (D : BlockShape n) (Q : BlockRefinement D)
    (v : Equiv.Perm (Fin n)) (hv : ∀ i, StrictMono fun a : Fin (D.size i) => v (D.index i a)) :
    ∀ k, StrictMono fun a : Fin ((D.flatten Q).size k) => v ((D.flatten Q).index k a) := by
  intro k a b hab
  change v ((D.flatten Q).index k a) < v ((D.flatten Q).index k b)
  rw [D.flatten_index, D.flatten_index]
  exact hv _ (index_strictMono _ _ hab)

theorem minimal_flatten :
    IsMinimalRepresentative (B.flatten (source w)) (C.flatten (target w)) w.1 :=
  ⟨strictMono_on_flatten_blocks B (source w) w.1 w.2.1,
    strictMono_on_flatten_blocks C (target w) w.1.symm w.2.2⟩

variable (F : Type u) [Field F]

/-- On each factor of the flattened source intersection, inverse conjugation reads the
matrix from the target factor with the same cell label. -/
def CyclicJacquetTableTransportStatement : Prop :=
  ∀ (hS : sourceLevi F B C w.1 = refinedLevi F B (source w))
    (hR : sourceLevi F C B w.1⁻¹ = refinedLevi F C (target w))
    (m : (C.flatten (target w)).Levi F) (k : Fin (B.flatten (source w)).length),
    (flattenedIntersectionConjugation F B C w.1 (source w) (target w) hS hR).symm m k =
      (reindex (finCongr (cellBlockEquiv_size w k))).symm (m (cellBlockEquiv w k))

theorem cyclicJacquetTableTransport : CyclicJacquetTableTransportStatement w F := by
  intro hS hR m k
  let hw := conjugatesLevi_flattened_intersections F B C w.1 (source w) (target w) hS hR
  rw [flattenedIntersectionConjugation_eq_leviConjugation _ _ _ _ _ _ _ _ hw]
  have readBlock (j : Fin (C.flatten (target w)).length)
      (hj : blockMap (B.flatten (source w)) (C.flatten (target w)) w.1 k = j) :
      (leviConjugation (B.flatten (source w)) (C.flatten (target w)) w.1 hw).symm m k =
        (reindex (finCongr ((size_blockMap hw k).trans
          (congrArg (C.flatten (target w)).size hj)))).symm (m j) := by
    subst j
    apply Units.ext
    ext a b
    exact leviConjugation_symm_block_entry (minimal_flatten w) hw m k a b
  exact readBlock _ (blockMap_eq_cellBlockEquiv w F hw k)

end

end Langlands.BaseChange.CyclicJacquetTableRefinement
