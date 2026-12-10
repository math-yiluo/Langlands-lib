import Langlands.Representation.Classification.LinkedSegmentOverlapShapes
import Langlands.Representation.Geometric.IntersectionChamberCoordinates
import Langlands.Representation.Geometric.RefinementUniqueness
import Langlands.Representation.Geometric.TwoBlockIntersectionCuts

/-! # The standard intersection refinement determined by a two-block cut -/

namespace Langlands.Geometric

open GeneralLinear
open Classification.QuotientHom
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe u

variable {n l : ℕ}

/-- Split a positive block after `l` coordinates, omitting empty parts. -/
def cutBlockShape (l : ℕ) (hn : 0 < n) : BlockShape n :=
  if h : 0 < l ∧ l < n then
    BlockShape.ofPair l (n - l) h.1 (by omega) (by omega)
  else oneBlock n hn

theorem cutBlockShape_of_proper (hn : 0 < n) (hl : 0 < l) (hlt : l < n) :
    cutBlockShape l hn =
      BlockShape.ofPair l (n - l) hl (by omega) (by omega) := by
  rw [cutBlockShape, dite_eq_left ⟨hl, hlt⟩]

theorem cutBlockShape_of_boundary (hn : 0 < n) (h : l = 0 ∨ l = n) :
    cutBlockShape l hn = oneBlock n hn := by
  rw [cutBlockShape, dite_eq_right (by omega)]

/-- A comparison of block labels is determined by the two sides of the cut. -/
theorem cutBlockShape_blockIndex_le_iff (hn : 0 < n) (hl : l ≤ n) (a b : Fin n) :
    blockIndex (cutBlockShape l hn) a ≤ blockIndex (cutBlockShape l hn) b ↔
      a.val < l ∨ l ≤ b.val := by
  by_cases h : 0 < l ∧ l < n
  · rw [cutBlockShape_of_proper hn h.1 h.2]
    exact blockIndex_le_iff_of_length_two
      (BlockShape.ofPair l (n - l) h.1 (by omega) (by omega)) rfl rfl a b
  · rw [cutBlockShape_of_boundary hn (by omega)]
    have hle := blockIndex_le_of_length_one (oneBlock n hn) rfl a b
    have ha := a.isLt
    exact ⟨fun _ => by omega, fun _ => hle⟩

/-- The first part consists of the entire block at a full cut, or the first
refined block at a proper cut. -/
theorem cutBlockShape_index_lt_iff (hn : 0 < n) (hl : l ≤ n)
    (k : Fin (cutBlockShape l hn).length) (a : Fin ((cutBlockShape l hn).size k)) :
    ((cutBlockShape l hn).index k a).val < l ↔
      l = n ∨ (0 < l ∧ l < n ∧ k.val = 0) := by
  by_cases h : 0 < l ∧ l < n
  · revert k
    rw [cutBlockShape_of_proper hn h.1 h.2]
    intro k a
    let P : BlockShape n := BlockShape.ofPair l (n - l) h.1 (by omega) (by omega)
    have hzero := blockIndex_val_eq_zero_iff P Nat.zero_lt_two (P.index k a)
    rw [blockIndex_index] at hzero
    change k.val = 0 ↔ (P.index k a).val < l at hzero
    simpa only [ne_of_lt h.2, false_or, h.1, h.2, true_and] using hzero.symm
  · have ha := ((cutBlockShape l hn).index k a).isLt
    omega

variable {B : BlockShape n}

/-- The source refinement obtained by cutting each block at its first-target cut. -/
def twoBlockSourceCut (w : MinimalRepresentatives B B.reverse) : BlockRefinement B :=
  fun i => cutBlockShape (firstTargetCut w i) (B.positive i)

private theorem firstTargetComparison (hB : B.length = 2)
    (w : MinimalRepresentatives B B.reverse) (i : Fin B.length) (a b : Fin (B.size i)) :
    blockIndex B.reverse (w.val (B.index i a)) ≤ blockIndex B.reverse (w.val (B.index i b)) ↔
      a.val < firstTargetCut w i ∨ firstTargetCut w i ≤ b.val := by
  have ha := blockIndex_reverse_eq_zero_iff w i a
  have hb := blockIndex_reverse_eq_zero_iff w i b
  have hla : (blockIndex B.reverse (w.val (B.index i a))).val < B.length :=
    (blockIndex B.reverse (w.val (B.index i a))).isLt
  have hlb : (blockIndex B.reverse (w.val (B.index i b))).val < B.length :=
    (blockIndex B.reverse (w.val (B.index i b))).isLt
  rw [Fin.le_iff_val_le_val]
  omega

/-- The actual intersection groups in the source are the groups of the cut refinement. -/
theorem isIntersectionRefinement_twoBlockSourceCut (R : Type u) [CommRing R]
    (hB : B.length = 2) (w : MinimalRepresentatives B B.reverse) :
    IsIntersectionRefinement (F := R) B B.reverse w.val (twoBlockSourceCut w) :=
  standardIntersections_of_comparisons R B B.reverse w.val (twoBlockSourceCut w)
    (fun i a b => (cutBlockShape_blockIndex_le_iff _ (firstTargetCut_le w i) a b).trans
      (firstTargetComparison hB w i a b).symm)

/-- Over a field the actual intersection determines the cut refinement uniquely. -/
theorem intersectionRefinement_eq_twoBlockSourceCut {F : Type u} [Field F]
    (hB : B.length = 2) (w : MinimalRepresentatives B B.reverse) {S : BlockRefinement B}
    (hS : IsIntersectionRefinement (F := F) B B.reverse w.val S) :
    S = twoBlockSourceCut w :=
  blockRefinement_eq_of_refinedLevi_eq B
    (hS.2.1.symm.trans (isIntersectionRefinement_twoBlockSourceCut F hB w).2.1)

/-- The first target scalar restricts to the refined factors in the initial parts. -/
theorem chamberIndex_eq_zero_iff_firstTargetCut {F : Type u} [Field F]
    (hB : B.length = 2) (w : MinimalRepresentatives B B.reverse) {S : BlockRefinement B}
    (hS : IsIntersectionRefinement (F := F) B B.reverse w.val S)
    (i : Fin B.length) (k : Fin (S i).length) :
    (chamberIndex B B.reverse w.val S (B.flattenBlockEquiv S ⟨i, k⟩)).val = 0 ↔
      firstTargetCut w i = B.size i ∨
        (0 < firstTargetCut w i ∧ firstTargetCut w i < B.size i ∧ k.val = 0) := by
  have h := intersectionRefinement_eq_twoBlockSourceCut hB w hS
  subst S
  rw [chamberIndex_flattenBlockEquiv B B.reverse w.val _ hS.2.1 i k
    ⟨0, (twoBlockSourceCut w i).positive k⟩, blockIndex_reverse_eq_zero_iff]
  exact cutBlockShape_index_lt_iff _ (firstTargetCut_le w i) _ _

/-- The two-block source intersection and the coordinates of the first target scalar. -/
def TwoBlockIntersectionRefinementStatement : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (B : BlockShape n) (w : MinimalRepresentatives B B.reverse),
    B.length = 2 →
    IsIntersectionRefinement (F := F) B B.reverse w.val (twoBlockSourceCut w) ∧
      ∀ (S : BlockRefinement B), IsIntersectionRefinement (F := F) B B.reverse w.val S →
        S = twoBlockSourceCut w ∧
          ∀ i (k : Fin (S i).length),
            (chamberIndex B B.reverse w.val S (B.flattenBlockEquiv S ⟨i, k⟩)).val = 0 ↔
              firstTargetCut w i = B.size i ∨
                (0 < firstTargetCut w i ∧ firstTargetCut w i < B.size i ∧ k.val = 0)

theorem twoBlockIntersectionRefinement : TwoBlockIntersectionRefinementStatement.{u} :=
  fun F _ _ _ w hB => ⟨isIntersectionRefinement_twoBlockSourceCut F hB w,
    fun _ hS => ⟨intersectionRefinement_eq_twoBlockSourceCut hB w hS,
      chamberIndex_eq_zero_iff_firstTargetCut hB w hS⟩⟩

end Langlands.Geometric
