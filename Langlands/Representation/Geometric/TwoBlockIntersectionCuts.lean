import Langlands.Representation.CuspidalSupport.TotalConjugatingCountProof
import Langlands.Representation.Geometric.LeadingOppositeFiltration
import Langlands.Representation.Geometric.RefinedOppositePieceMinimal
import Langlands.Representation.Geometric.WeylBlockLabels

/-! # The cut parameter for minimal two-block representatives -/

namespace Langlands.Geometric

open GeneralLinear
open scoped BigOperators

variable {n : ℕ} {B : BlockShape n}

/-- Number of coordinates of source block `i` that land in the first reversed block. -/
def firstTargetCut (w : MinimalRepresentatives B B.reverse) (i : Fin B.length) : ℕ :=
  (Finset.univ.filter fun a : Fin (B.size i) =>
    (blockIndex B.reverse (w.val (B.index i a))).val = 0).card

/-- The first reversed block receives an initial interval from each source block. -/
theorem blockIndex_reverse_eq_zero_iff (w : MinimalRepresentatives B B.reverse)
    (i : Fin B.length) (a : Fin (B.size i)) :
    (blockIndex B.reverse (w.val (B.index i a))).val = 0 ↔
      a.val < firstTargetCut w i := by
  refine (Fin.lt_card_filter_univ_iff_apply_of_imp
    (fun b : Fin (B.size i) => (blockIndex B.reverse (w.val (B.index i b))).val = 0)
    (fun b c hcb hb => ?_)).symm
  have h : (blockIndex B.reverse (w.val (B.index i c))).val ≤
      (blockIndex B.reverse (w.val (B.index i b))).val :=
    blockIndex_monotone B.reverse ((w.property.1 i).monotone hcb)
  omega

/-- A source interval has at most as many coordinates as its ambient block. -/
theorem firstTargetCut_le (w : MinimalRepresentatives B B.reverse) (i : Fin B.length) :
    firstTargetCut w i ≤ B.size i := by
  unfold firstTargetCut
  simpa using Finset.card_filter_le Finset.univ
    (fun a : Fin (B.size i) => (blockIndex B.reverse (w.val (B.index i a))).val = 0)

/-- The source cuts partition the first reversed block. -/
theorem sum_firstTargetCut (w : MinimalRepresentatives B B.reverse)
    (j : Fin B.reverse.length) (hj : j.val = 0) :
    (∑ i, firstTargetCut w i) = B.reverse.size j := by
  let e : (Σ i, {a : Fin (B.size i) //
      (blockIndex B.reverse (w.val (B.index i a))).val = 0}) ≃
      {s : B.Index // (blockIndex B.reverse (w.val (B.indexEquiv s))).val = 0} :=
    { toFun := fun ⟨i, a⟩ => ⟨⟨i, a.val⟩, a.property⟩
      invFun := fun ⟨⟨i, a⟩, h⟩ => ⟨i, ⟨a, h⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h := Nat.card_congr (e.trans
    ((B.indexEquiv.trans w.val).subtypeEquiv
      (q := fun a => blockIndex B.reverse a = j) (fun s => by
        change (blockIndex B.reverse (w.val (B.indexEquiv s))).val = 0 ↔
          blockIndex B.reverse (w.val (B.indexEquiv s)) = j
        rw [← hj, Fin.val_inj])))
  rw [Nat.card_sigma, CuspidalSupport.TotalConjugatingCount.card_blockIndex_fiber] at h
  simpa only [firstTargetCut, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- The two source cuts add up to the size of the second source block. -/
theorem firstTargetCut_add_of_length_two (hB : B.length = 2)
    (w : MinimalRepresentatives B B.reverse) :
    firstTargetCut w (Fin.cast hB.symm 0) + firstTargetCut w (Fin.cast hB.symm 1) =
      B.size (Fin.cast hB.symm 1) := by
  have hrev : (Fin.cast hB.symm (0 : Fin 2)).rev = Fin.cast hB.symm 1 := by
    apply Fin.ext
    simp [Fin.val_rev, hB]
  have h := (Equiv.sum_comp (finCongr hB.symm) (firstTargetCut w)).trans
    ((sum_firstTargetCut w (Fin.cast hB.symm 0) rfl).trans (congrArg B.size hrev))
  simpa only [Fin.sum_univ_two, finCongr_apply] using h

/-- In the two-block case, the first source cut determines the second. -/
theorem firstTargetCut_second (hB : B.length = 2)
    (w : MinimalRepresentatives B B.reverse) :
    firstTargetCut w (Fin.cast hB.symm 1) =
      B.size (Fin.cast hB.symm 1) - firstTargetCut w (Fin.cast hB.symm 0) := by
  have := firstTargetCut_add_of_length_two hB w
  omega

/-- The first source cut is bounded by the size of both blocks. -/
theorem firstTargetCut_first_le_min (hB : B.length = 2)
    (w : MinimalRepresentatives B B.reverse) :
    firstTargetCut w (Fin.cast hB.symm 0) ≤
      min (B.size (Fin.cast hB.symm 0)) (B.size (Fin.cast hB.symm 1)) := by
  refine le_min (firstTargetCut_le w _) ?_
  have := firstTargetCut_add_of_length_two hB w
  omega

/-- The cut in the first source block determines a minimal two-block representative. -/
theorem firstTargetCut_first_injective (hB : B.length = 2) :
    Function.Injective (fun w : MinimalRepresentatives B B.reverse =>
      firstTargetCut w (Fin.cast hB.symm 0)) := by
  intro w v hwv
  change firstTargetCut w (Fin.cast hB.symm 0) = firstTargetCut v (Fin.cast hB.symm 0) at hwv
  have hcut (i : Fin B.length) : firstTargetCut w i = firstTargetCut v i := by
    have hi : i = Fin.cast hB.symm 0 ∨ i = Fin.cast hB.symm 1 := by
      have h := i.isLt
      simp only [← Fin.val_inj, Fin.val_cast, Fin.val_zero, Fin.val_one]
      omega
    rcases hi with rfl | rfl
    · exact hwv
    · rw [firstTargetCut_second hB w, firstTargetCut_second hB v, hwv]
  apply Subtype.ext
  refine eq_of_block_labels w.property v.property (fun a => ?_)
  obtain ⟨i, b, rfl⟩ := CuspidalSupport.TotalConjugatingCount.index_surjective B a
  have hw := blockIndex_reverse_eq_zero_iff w i b
  have hv := blockIndex_reverse_eq_zero_iff v i b
  rw [hcut i] at hw
  have hltw := (blockIndex B.reverse (w.val (B.index i b))).isLt
  have hltv := (blockIndex B.reverse (v.val (B.index i b))).isLt
  change _ < B.length at hltw hltv
  apply Fin.ext
  omega

/-- The block-swapping representative has cut zero. -/
theorem firstTargetCut_first_inverseReversalMinimal (hB : B.length = 2) :
    firstTargetCut (inverseReversalMinimal B) (Fin.cast hB.symm 0) = 0 := by
  rw [firstTargetCut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  change (blockIndex B.reverse (B.reversePermutation.symm
    (B.index (Fin.cast hB.symm 0) a))).val = 0 at ha
  rw [RefinedOppositePieceTransport.blockIndex_reversePermutation_symm,
    blockIndex_index] at ha
  simp [Fin.val_rev, hB] at ha

/-- Zero cut characterizes the block-swapping representative. -/
theorem firstTargetCut_first_eq_zero_iff (hB : B.length = 2)
    (w : MinimalRepresentatives B B.reverse) :
    firstTargetCut w (Fin.cast hB.symm 0) = 0 ↔ w = inverseReversalMinimal B := by
  rw [← firstTargetCut_first_inverseReversalMinimal hB,
    (firstTargetCut_first_injective hB).eq_iff]

/-- The first source cut parameterizes minimal representatives for two blocks.
The cuts determine the destination of every source coordinate. -/
def TwoBlockIntersectionCutsStatement : Prop :=
  ∀ (n : ℕ) (B : BlockShape n) (hB : B.length = 2),
    let b₀ : Fin B.length := Fin.cast hB.symm 0
    let b₁ : Fin B.length := Fin.cast hB.symm 1
    Function.Injective (fun w : MinimalRepresentatives B B.reverse => firstTargetCut w b₀) ∧
      ∀ w : MinimalRepresentatives B B.reverse,
        let l := firstTargetCut w b₀
        l ≤ min (B.size b₀) (B.size b₁) ∧
          firstTargetCut w b₁ = B.size b₁ - l ∧
          (l = 0 ↔ w = inverseReversalMinimal B) ∧
          ∀ i (a : Fin (B.size i)),
            (blockIndex B.reverse (w.val (B.index i a))).val = 0 ↔
              a.val < firstTargetCut w i

theorem twoBlockIntersectionCuts : TwoBlockIntersectionCutsStatement := by
  intro n B hB
  exact ⟨firstTargetCut_first_injective hB, fun w =>
    ⟨firstTargetCut_first_le_min hB w, firstTargetCut_second hB w,
      firstTargetCut_first_eq_zero_iff hB w, blockIndex_reverse_eq_zero_iff w⟩⟩

end Langlands.Geometric
