import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopTail
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Removing the lowest entry of the first centered segment -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
open private segmentOwner_reversal segmentParameter_reflection from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction
open private segmentTopTailLeadingLength_real from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopTail

variable {m : ℕ}

/-- Shortening from the bottom reduces the first length by one. -/
abbrev segmentBottomHeadLengths (k : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  segmentTopTailLengths k

/-- After bottom deletion the first center rises by one half. -/
abbrev segmentBottomHeadCenters (x : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons (x 0 + 1 / 2) (x ∘ Fin.succ)

/-- The surviving fine position in the full tuple. -/
abbrev segmentBottomHeadEntry (k : Fin (m + 1) → ℕ) (hk : 0 < k 0)
    (j : Fin (∑ i, (segmentBottomHeadLengths k i + 1))) :
    Fin (∑ i, (k i + 1)) :=
  segmentReversal k (segmentTopTailIndex k hk (segmentReversal (segmentBottomHeadLengths k) j).succ)

/-- Each surviving entry retains its original segment label and its complex exponent. -/
theorem segmentBottomHead_data (k : Fin (m + 1) → ℕ) (x : Fin (m + 1) → ℂ)
    (hk : 0 < k 0) (j : Fin (∑ i, (segmentBottomHeadLengths k i + 1))) :
    ((segmentPosition k).symm (segmentBottomHeadEntry k hk j)).1 =
        ((segmentPosition (segmentBottomHeadLengths k)).symm j).1 ∧
      segmentParameter k x (segmentBottomHeadEntry k hk j) =
        segmentParameter (segmentBottomHeadLengths k) (segmentBottomHeadCenters x) j := by
  let k' := segmentBottomHeadLengths k
  let xRef : Fin (m + 1) → ℂ := fun i => -star (x i)
  let jRef := segmentReversal k' j
  have hcenters : segmentTopTailCenters xRef = fun i => -star (segmentBottomHeadCenters x i) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change -star (x 0) - 1 / 2 = -star (x 0 + 1 / 2)
    simp [sub_eq_add_neg, add_comm]
  obtain ⟨hl, hp⟩ := segmentTopTail_data k xRef hk jRef
  change ((segmentPosition k).symm (segmentReversal k (segmentTopTailIndex k hk jRef.succ))).1 =
        ((segmentPosition k').symm j).1 ∧ _
  refine ⟨?_, ?_⟩
  · rw [segmentOwner_reversal, hl, segmentOwner_reversal]
  · have hfull := segmentParameter_reflection k x (segmentBottomHeadEntry k hk j)
    have hshort := segmentParameter_reflection k' (segmentBottomHeadCenters x) j
    have hinv := (segmentReversal k).symm_apply_apply (segmentTopTailIndex k hk jRef.succ)
    rw [segmentReversal_symm] at hinv
    change segmentParameter k (fun i => -star (x i))
      (segmentReversal k (segmentReversal k (segmentTopTailIndex k hk jRef.succ))) = _ at hfull
    rw [hinv] at hfull
    rw [hcenters] at hp
    exact star_injective (neg_injective (hfull.symm.trans (hp.trans hshort)))

/-- Append the deleted lowest entry after an ordering of the surviving entries. -/
abbrev segmentBottomHeadOrder (k : Fin (m + 1) → ℕ) (hk : 0 < k 0)
    (q : Equiv.Perm (Fin (∑ i, (segmentBottomHeadLengths k i + 1)))) :
    Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  (segmentTopTailIndex k hk).symm.trans
    ((finRotate _).trans
      ((Equiv.Perm.decomposeFin.symm (0, segmentReversal (segmentBottomHeadLengths k) * q)).trans
        ((segmentTopTailIndex k hk).trans (segmentReversal k))))

theorem segmentBottomHeadOrder_last (k : Fin (m + 1) → ℕ) (hk : 0 < k 0)
    (q : Equiv.Perm (Fin (∑ i, (segmentBottomHeadLengths k i + 1)))) :
    segmentBottomHeadOrder k hk q (segmentTopTailIndex k hk (Fin.last _)) =
      segmentPosition k ⟨0, Fin.last _⟩ := by
  simp only [segmentBottomHeadOrder, Equiv.trans_apply, Equiv.symm_apply_apply, finRotate_last,
    Equiv.Perm.decomposeFin_symm_apply_zero, segmentTopTailIndex_zero, segmentReversal_position]
  rfl

theorem segmentBottomHeadOrder_castSucc (k : Fin (m + 1) → ℕ) (hk : 0 < k 0)
    (q : Equiv.Perm (Fin (∑ i, (segmentBottomHeadLengths k i + 1))))
    (j : Fin (∑ i, (segmentBottomHeadLengths k i + 1))) :
    segmentBottomHeadOrder k hk q (segmentTopTailIndex k hk j.castSucc) =
      segmentBottomHeadEntry k hk (q j) := by
  have hrot : finRotate _ j.castSucc = j.succ := finRotate_of_lt j.isLt
  simp only [segmentBottomHeadOrder, Equiv.trans_apply, Equiv.symm_apply_apply, hrot,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
    Equiv.Perm.mul_apply, segmentBottomHeadEntry]

/-- A decreasing ordering remains decreasing when a globally minimal entry is appended. -/
theorem segmentBottomHeadOrder_antitone (k : Fin (m + 1) → ℕ) (x : Fin (m + 1) → ℂ)
    (hk : 0 < k 0)
    (hmin : ∀ i, (x 0).re - (k 0 : ℝ) / 2 ≤ (x i).re - (k i : ℝ) / 2)
    (q : Equiv.Perm (Fin (∑ i, (segmentBottomHeadLengths k i + 1))))
    (hq : Antitone (fun j => (segmentParameter (segmentBottomHeadLengths k)
      (segmentBottomHeadCenters x) (q j)).re)) :
    Antitone (fun j => (segmentParameter k x (segmentBottomHeadOrder k hk q j)).re) := by
  have hbottom (j : Fin (∑ i, (k i + 1))) :
      (segmentParameter k x (segmentPosition k ⟨0, Fin.last _⟩)).re ≤
        (segmentParameter k x j).re := by
    obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
    rw [segmentParameter_position, segmentParameter_position]
    simp only [Complex.add_re, Complex.ofReal_re, Fin.val_last]
    have ha : (a.val : ℝ) ≤ k i := by exact_mod_cast (Nat.le_of_lt_succ a.isLt)
    linarith [hmin i]
  let e := segmentTopTailIndex k hk
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change i ≤ j at hij
  revert hij
  refine Fin.lastCases ?_ ?_ j
  · intro _
    dsimp only
    rw [segmentBottomHeadOrder_last k hk q]
    exact hbottom _
  · intro j
    refine Fin.lastCases ?_ ?_ i
    · intro hij
      exact False.elim (Nat.not_le_of_lt j.isLt hij)
    · intro i hij
      dsimp only
      rw [segmentBottomHeadOrder_castSucc k hk q, segmentBottomHeadOrder_castSucc k hk q,
        (segmentBottomHead_data k x hk (q i)).2, (segmentBottomHead_data k x hk (q j)).2]
      exact hq hij

/-- Deleting a lowest entry preserves nonseparation when its segment has
minimal lower endpoint and, in case of equality, minimal upper endpoint. -/
def CenteredSegmentBottomHeadNonseparationStatement : Prop :=
  ∀ (k : Fin 2 → ℕ) (x : Fin 2 → ℂ), 0 < k 0 →
    (x 0).re - (k 0 : ℝ) / 2 ≤ (x 1).re - (k 1 : ℝ) / 2 →
    ((x 0).re - (k 0 : ℝ) / 2 = (x 1).re - (k 1 : ℝ) / 2 →
      (x 0).re + (k 0 : ℝ) / 2 ≤ (x 1).re + (k 1 : ℝ) / 2) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
      let k' := segmentBottomHeadLengths k
      let x' := segmentBottomHeadCenters x
      ¬ SegmentEndpointsSeparated ((x' 0).re - (k' 0 : ℝ) / 2) ((x' 0).re + (k' 0 : ℝ) / 2)
        ((x' 1).re - (k' 1 : ℝ) / 2) ((x' 1).re + (k' 1 : ℝ) / 2)

theorem segmentBottomHead_not_separated : CenteredSegmentBottomHeadNonseparationStatement := by
  intro k x hk hlower hupper hx
  change ¬ SegmentEndpointsSeparated ((x 0 + 1 / 2).re - (segmentTopTailLengths k 0 : ℝ) / 2)
    ((x 0 + 1 / 2).re + (segmentTopTailLengths k 0 : ℝ) / 2)
    ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)
  rw [segmentTopTailLeadingLength_real k hk, Complex.add_re]
  norm_num
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · have h := hupper (by linarith)
    linarith
  · exact hx (Or.inr ⟨by linarith, by linarith⟩)

end Langlands.NormalizedIntertwining.Archimedean
