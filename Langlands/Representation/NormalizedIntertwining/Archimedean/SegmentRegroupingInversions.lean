import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRefinementParameters

/-! # Inversions of the regrouping and segment reversal permutations -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement

open GeneralLinear Geometric

set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ) {C : ∀ i, BlockShape (n i + 1)}
  (v : ∀ i, Fin (C i).length → ℝ) (s : Fin m → ℂ)

local notation "P" => Equiv.Perm (Fin (∑ i, (k i + 1)))

private theorem inversion_nonneg_of_labels {L : Type} {r : ℕ} (e e' : L ≃ Fin r)
    (σ : Equiv.Perm (Fin r)) (t : Fin r → ℂ) (z : L → ℂ)
    (hσ : ∀ x, σ (e x) = e' x) (ht : ∀ x, t (e x) = z x)
    (h : ∀ x y, e x < e y → e' y < e' x → 0 < (z x - z y).re) :
    ∀ ij ∈ permutationInversions r σ, 0 ≤ (t ij.1 - t ij.2).re := by
  rintro ⟨i, j⟩ hij
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  obtain ⟨hxy, hi⟩ := (mem_permutationInversions_iff _ _ _).mp hij
  change σ (e y) < σ (e x) at hi
  rw [hσ, hσ] at hi
  change 0 ≤ (t (e x) - t (e y)).re
  rw [ht, ht]
  exact (h x y hxy hi).le

private theorem inversion_copy_grouped (hv : ∀ i l, |v i l| < 1 / 2) {x y : Label k C}
    (h : (copyLabel k C 1).symm x < (copyLabel k C 1).symm y)
    (hg : groupedPosition k C y < groupedPosition k C x) :
    0 < (labelParameter k v s x - labelParameter k v s y).re := by
  rw [copyPosition_one_lt_iff] at h
  rcases h with hi | ⟨hi, hc | ⟨_, hl⟩⟩
  · exact False.elim (hg.asymm ((groupedPosition_lt_iff k C x y).mpr (Or.inl hi)))
  · exact labelParameter_pos_of_copy_lt k v s hv hi hc
  · exact False.elim (hg.asymm ((groupedPosition_lt_iff k C x y).mpr (Or.inr ⟨hi, Or.inl hl⟩)))

private theorem inversion_grouped_reversal (hv : ∀ i l, |v i l| < 1 / 2) {x y : Label k C}
    (h : groupedPosition k C x < groupedPosition k C y)
    (hg : groupedPosition k C (reverseLabel k C y) < groupedPosition k C (reverseLabel k C x)) :
    0 < (labelParameter k v s x - labelParameter k v s y).re := by
  rw [groupedPosition_lt_iff] at h
  rcases h with hi | ⟨hi, hl | ⟨_, hc⟩⟩
  · exact False.elim (hg.asymm ((groupedPosition_lt_iff k C _ _).mpr (Or.inl hi)))
  · exact False.elim (hg.asymm ((groupedPosition_lt_iff k C _ _).mpr (Or.inr ⟨hi, Or.inl hl⟩)))
  · exact labelParameter_pos_of_copy_lt k v s hv hi hc

private theorem inversion_grouped_copy (hv : ∀ i l, |v i l| < 1 / 2) {x y : Label k C}
    (hg : groupedPosition k C x < groupedPosition k C y)
    (h : (copyLabel k C 1).symm y < (copyLabel k C 1).symm x) :
    0 < (labelParameter k v s (reverseLabel k C x) - labelParameter k v s (reverseLabel k C y)).re := by
  have hxy := (groupedPosition_lt_iff k C x y).mp hg
  rw [copyPosition_one_lt_iff] at h
  obtain ⟨hi, hc⟩ : x.1.1 = y.1.1 ∧ y.2.val < x.2.val := by omega
  refine labelParameter_pos_of_copy_lt k v s hv
    (x := reverseLabel k C x) (y := reverseLabel k C y) hi ?_
  simp only [reverseLabel_snd, Fin.val_rev]
  change k x.1.1 + 1 - (x.2.val + 1) < k y.1.1 + 1 - (y.2.val + 1)
  have hk := congrArg k hi
  have hx := x.2.isLt
  have hy := y.2.isLt
  omega

/-- The passage from copy order to grouped order, the grouped reversal, and the return
from the reversed grouped order all lie in the closed positive inversion cone. -/
theorem regrouping_inversion_bounds (p : P) (hv : ∀ i l, |v i l| < 1 / 2) :
    let E := flatShape k C p
    let ξ := toCopies k C p
    let ν := toGrouped k C p
    let R := groupedReversal k C p
    let T := ξ * ν⁻¹
    let V := ν * ξ⁻¹
    let t := copyParameter k v s p
    let tr := permutedParameter (B := E) ξ t
    let tg := permutedParameter (B := E) ν t
    let tu := permutedParameter (B := permutedShape E ν) R tg
    (∀ ij ∈ permutationInversions E.length V, 0 ≤ (tr ij.1 - tr ij.2).re) ∧
      (∀ ij ∈ permutationInversions E.length R, 0 ≤ (tg ij.1 - tg ij.2).re) ∧
      (∀ ij ∈ permutationInversions E.length T, 0 ≤ (tu ij.1 - tu ij.2).re) := by
  intro E ξ ν R T V t tr tg tu
  let e := copyPositionIn k C p
  let g := groupedPositionIn k C p
  have hr (x : Label k C) : ξ ((copyLabel k C p).symm x) = e x := by
    simp only [ξ, toCopies, e, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hg (x : Label k C) : ν ((copyLabel k C p).symm x) = g x := rfl
  have hR (x : Label k C) : R (g x) = g (reverseLabel k C x) := by
    simp only [R, groupedReversal, g, Equiv.trans_apply, Equiv.symm_apply_apply]
  have ht (x : Label k C) : T (g x) = e x := by
    rw [← hg]
    change ξ (ν.symm (ν ((copyLabel k C p).symm x))) = e x
    rw [Equiv.symm_apply_apply, hr]
  have hV (x : Label k C) : V (e x) = g x := by
    rw [← hr]
    change ν (ξ.symm (ξ ((copyLabel k C p).symm x))) = g x
    rw [Equiv.symm_apply_apply, hg]
  have htr (x : Label k C) : tr (e x) = labelParameter k v s x := by
    rw [← hr]
    change t (ξ.symm (ξ ((copyLabel k C p).symm x))) = _
    rw [ξ.symm_apply_apply]
    exact congrArg (labelParameter k v s) ((copyLabel k C p).apply_symm_apply x)
  have htg (x : Label k C) : tg (g x) = labelParameter k v s x := by
    rw [← hg]
    change t (ν.symm (ν ((copyLabel k C p).symm x))) = _
    rw [ν.symm_apply_apply]
    exact congrArg (labelParameter k v s) ((copyLabel k C p).apply_symm_apply x)
  have htu (x : Label k C) : tu (g x) = labelParameter k v s (reverseLabel k C x) := by
    rw [← reverseLabel_reverseLabel k C x, ← hR]
    change tg (R.symm (R (g (reverseLabel k C x)))) = _
    rw [R.symm_apply_apply, htg, reverseLabel_reverseLabel]
  refine ⟨inversion_nonneg_of_labels e g V tr _ hV htr ?_,
    inversion_nonneg_of_labels g ((reverseLabel k C).trans g) R tg _ hR htg ?_,
    inversion_nonneg_of_labels g e T tu _ ht htu ?_⟩
  · intro x y he hgroup
    apply inversion_copy_grouped k v s hv
    · simpa only [e, Fin.lt_def, copyPositionIn_val] using he
    · simpa only [g, Fin.lt_def, groupedPositionIn_val] using hgroup
  · intro x y hgroup hreverse
    apply inversion_grouped_reversal k v s hv
    · simpa only [g, Fin.lt_def, groupedPositionIn_val] using hgroup
    · simpa only [Equiv.trans_apply, g, Fin.lt_def, groupedPositionIn_val] using hreverse
  · intro x y hgroup he
    apply inversion_grouped_copy k v s hv
    · simpa only [g, Fin.lt_def, groupedPositionIn_val] using hgroup
    · simpa only [e, Fin.lt_def, copyPositionIn_val] using he

end Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement
