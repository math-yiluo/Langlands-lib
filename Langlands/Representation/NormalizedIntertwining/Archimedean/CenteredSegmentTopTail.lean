import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSplit
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
import Mathlib.GroupTheory.Perm.Fin

/-! # Removing the highest entry of the first centered segment -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus
open private segmentPosition_zero_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSegment
open private segmentPosition_succ_val from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLeadingSplit

variable {m : ℕ}

/-- Lower the first length by one, keeping the other lengths. -/
abbrev segmentTopTailLengths (k : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cons (k 0 - 1) (k ∘ Fin.succ)

/-- Lower the first center by one half, keeping the other centers. -/
abbrev segmentTopTailCenters (x : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons (x 0 - 1 / 2) (x ∘ Fin.succ)

theorem segmentTopTailLength_succ (k : Fin (m + 1) → ℕ) (hk : 0 < k 0) :
    (∑ i, (segmentTopTailLengths k i + 1)) + 1 = ∑ i, (k i + 1) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [segmentTopTailLengths, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  omega

private theorem segmentTopTailLeadingLength (k : Fin (m + 1) → ℕ) (hk : 0 < k 0) :
    segmentTopTailLengths k 0 + 1 = k 0 := by
  simp only [segmentTopTailLengths, Fin.cons_zero]
  omega

private theorem segmentTopTailLeadingLength_real (k : Fin (m + 1) → ℕ) (hk : 0 < k 0) :
    (segmentTopTailLengths k 0 : ℝ) = (k 0 : ℝ) - 1 := by
  have h := segmentTopTailLeadingLength k hk
  have h' : (segmentTopTailLengths k 0 : ℝ) + 1 = (k 0 : ℝ) := by exact_mod_cast h
  linarith

/-- Identify the original positions with a first slot followed by the shortened tuple. -/
abbrev segmentTopTailIndex (k : Fin (m + 1) → ℕ) (hk : 0 < k 0) :=
  finCongr (segmentTopTailLength_succ k hk)

@[simp]
theorem segmentTopTailIndex_zero (k : Fin (m + 1) → ℕ) (hk : 0 < k 0) :
    segmentTopTailIndex k hk 0 = segmentPosition k ⟨0, 0⟩ := by
  apply Fin.ext
  rw [segmentPosition_zero_val]
  rfl

/-- Under this identification the surviving entries keep their segment and parameter. -/
theorem segmentTopTail_data (k : Fin (m + 1) → ℕ) (x : Fin (m + 1) → ℂ)
    (hk : 0 < k 0) (j : Fin (∑ i, (segmentTopTailLengths k i + 1))) :
    ((segmentPosition k).symm (segmentTopTailIndex k hk j.succ)).1 =
        ((segmentPosition (segmentTopTailLengths k)).symm j).1 ∧
      segmentParameter k x (segmentTopTailIndex k hk j.succ) =
        segmentParameter (segmentTopTailLengths k) (segmentTopTailCenters x) j := by
  let k' := segmentTopTailLengths k
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k').surjective j
  rw [(segmentPosition k').symm_apply_apply]
  revert a
  refine Fin.cases ?_ ?_ i
  · intro a
    let b : Fin (k 0 + 1) := a.succ.cast (congrArg (· + 1) (segmentTopTailLeadingLength k hk))
    have hpos : segmentTopTailIndex k hk (segmentPosition k' ⟨0, a⟩).succ =
        segmentPosition k ⟨0, b⟩ := by
      apply Fin.ext
      change (segmentPosition k' ⟨0, a⟩).val + 1 = _
      rw [segmentPosition_zero_val, segmentPosition_zero_val]
      rfl
    rw [hpos, Equiv.symm_apply_apply, segmentParameter_position, segmentParameter_position]
    refine ⟨rfl, ?_⟩
    change (↑((k 0 : ℝ) / 2 - ((a.val + 1 : ℕ) : ℝ)) : ℂ) + x 0 =
      (↑((segmentTopTailLengths k 0 : ℝ) / 2 - (a.val : ℝ)) : ℂ) + (x 0 - 1 / 2)
    rw [segmentTopTailLeadingLength_real k hk]
    push_cast
    ring
  · intro i a
    let b : Fin (k i.succ + 1) := a
    have hpos : segmentTopTailIndex k hk (segmentPosition k' ⟨i.succ, a⟩).succ =
        segmentPosition k ⟨i.succ, b⟩ := by
      apply Fin.ext
      change (segmentPosition k' ⟨i.succ, a⟩).val + 1 = _
      rw [segmentPosition_succ_val k' i a, segmentPosition_succ_val k i b]
      change k' 0 + 1 + (segmentPosition (k ∘ Fin.succ) ⟨i, b⟩).val + 1 =
        k 0 + 1 + (segmentPosition (k ∘ Fin.succ) ⟨i, b⟩).val
      rw [segmentTopTailLeadingLength k hk]
      omega
    rw [hpos, Equiv.symm_apply_apply, segmentParameter_position k x i.succ b,
      segmentParameter_position (segmentTopTailLengths k) (segmentTopTailCenters x) i.succ a]
    exact ⟨rfl, rfl⟩

/-- A decreasing ordering of the surviving entries can be prefixed by the
removed entry when its upper endpoint is maximal. -/
theorem segmentTopTailOrder_antitone (k : Fin (m + 1) → ℕ) (x : Fin (m + 1) → ℂ)
    (hk : 0 < k 0)
    (hmax : ∀ i, (x i).re + (k i : ℝ) / 2 ≤ (x 0).re + (k 0 : ℝ) / 2)
    (q : Equiv.Perm (Fin (∑ i, (segmentTopTailLengths k i + 1))))
    (hq : Antitone (fun j => (segmentParameter (segmentTopTailLengths k)
      (segmentTopTailCenters x) (q j)).re)) :
    Antitone (fun j => (segmentParameter k x
      ((segmentTopTailIndex k hk).permCongr (Equiv.Perm.decomposeFin.symm (0, q)) j)).re) := by
  let e := segmentTopTailIndex k hk
  have htop (j : Fin (∑ i, (k i + 1))) :
      (segmentParameter k x j).re ≤ (segmentParameter k x (e 0)).re := by
    obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
    rw [segmentTopTailIndex_zero, segmentParameter_position, segmentParameter_position]
    simp only [Complex.add_re, Complex.ofReal_re, Fin.val_zero, Nat.cast_zero, sub_zero]
    linarith [hmax i, Nat.cast_nonneg (α := ℝ) a.val]
  intro i j hij
  dsimp only
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply]
  have hij' : e.symm i ≤ e.symm j := hij
  generalize e.symm i = a at hij' ⊢
  generalize e.symm j = b at hij' ⊢
  revert hij'
  refine Fin.cases ?_ ?_ a
  · intro _
    rw [Equiv.Perm.decomposeFin_symm_apply_zero]
    exact htop _
  · intro a
    refine Fin.cases ?_ ?_ b
    · intro hab
      change a.val + 1 ≤ 0 at hab
      omega
    · intro b hab
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
      rw [(segmentTopTail_data k x hk (q b)).2, (segmentTopTail_data k x hk (q a)).2]
      change a.val + 1 ≤ b.val + 1 at hab
      exact hq (Nat.le_of_add_le_add_right hab)

/-- At lexicographically maximal upper and lower endpoints, deleting the
highest entry of the first segment preserves nonseparation. -/
def CenteredSegmentTopTailNonseparationStatement : Prop :=
  ∀ (k : Fin 2 → ℕ) (x : Fin 2 → ℂ), 0 < k 0 →
    (x 1).re + (k 1 : ℝ) / 2 ≤ (x 0).re + (k 0 : ℝ) / 2 →
    ((x 1).re + (k 1 : ℝ) / 2 = (x 0).re + (k 0 : ℝ) / 2 →
      (x 1).re - (k 1 : ℝ) / 2 ≤ (x 0).re - (k 0 : ℝ) / 2) →
    (¬ SegmentEndpointsSeparated ((x 0).re - (k 0 : ℝ) / 2) ((x 0).re + (k 0 : ℝ) / 2)
      ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)) →
      let k' := segmentTopTailLengths k
      let x' := segmentTopTailCenters x
      ¬ SegmentEndpointsSeparated ((x' 0).re - (k' 0 : ℝ) / 2) ((x' 0).re + (k' 0 : ℝ) / 2)
        ((x' 1).re - (k' 1 : ℝ) / 2) ((x' 1).re + (k' 1 : ℝ) / 2)

theorem segmentTopTail_not_separated : CenteredSegmentTopTailNonseparationStatement := by
  intro k x hk hupper hlower hx
  change ¬ SegmentEndpointsSeparated (((x 0 - 1 / 2)).re - (segmentTopTailLengths k 0 : ℝ) / 2)
    ((x 0 - 1 / 2).re + (segmentTopTailLengths k 0 : ℝ) / 2)
    ((x 1).re - (k 1 : ℝ) / 2) ((x 1).re + (k 1 : ℝ) / 2)
  rw [segmentTopTailLeadingLength_real k hk, Complex.sub_re]
  norm_num
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · exact hx (Or.inl ⟨by linarith, by linarith⟩)
  · have h := hlower (by linarith)
    linarith

end Langlands.NormalizedIntertwining.Archimedean
