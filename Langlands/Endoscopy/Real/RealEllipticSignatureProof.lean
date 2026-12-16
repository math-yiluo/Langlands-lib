import Langlands.Endoscopy.Real.RealEllipticSignatureStatement
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Logic.Equiv.Fintype

/-! # Signature criterion for definite real planes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal

namespace EllipticPlanes

section Diagonal

variable {ι : Type} [Fintype ι]

private def diagonal (w : ι → ℤˣ) (x y : ι → ℝ) : ℝ :=
  ∑ i, 2 * ((w i : ℤ) : ℝ) * (x i * y i)

private def countPos (w : ι → ℤˣ) : ℕ := Fintype.card {i // w i = 1}

private lemma countPos_sum (w : ι → ℤˣ) :
    countPos w = ∑ i, if w i = 1 then 1 else 0 := by
  simp [countPos, Fintype.card_subtype]

open QuadraticMap in
private lemma diagonal_index (w : ι → ℤˣ) :
    sigPos (weightedSumSquares ℝ fun i => 2 * ((w i : ℤ) : ℝ)) = countPos w := by
  rw [QuadraticForm.sigPos_weightedSumSquares]
  have h : {i | 0 < 2 * ((w i : ℤ) : ℝ)} = {i | w i = 1} := by
    ext i
    rcases Int.units_eq_one_or (w i) with hi | hi <;> norm_num [hi]
  rw [h]
  exact (Set.fintypeCard_eq_ncard {i | w i = 1}).symm

private lemma diagonal_iff (v w : ι → ℤˣ) :
    (∃ e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), ∀ x y, diagonal w (e x) (e y) = diagonal v x y) ↔
      countPos w = countPos v := by
  constructor
  · rintro ⟨e, he⟩
    have h : QuadraticMap.Equivalent
        (QuadraticMap.weightedSumSquares ℝ fun i => 2 * ((v i : ℤ) : ℝ))
        (QuadraticMap.weightedSumSquares ℝ fun i => 2 * ((w i : ℤ) : ℝ)) := by
      refine ⟨e, fun x => ?_⟩
      simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, diagonal] using! he x x
    rw [← diagonal_index, ← diagonal_index, h.sigPos_eq]
  · intro h
    let f : {i // w i = 1} ≃ {i // v i = 1} := Fintype.equivOfCardEq h
    have hf (i : ι) : w i = v (f.extendSubtype i) := by
      by_cases hi : w i = 1
      · exact hi.trans (f.extendSubtype_mem i hi).symm
      · exact ((Int.units_eq_one_or _).resolve_left hi).trans
          ((Int.units_eq_one_or _).resolve_left (f.extendSubtype_not_mem i hi)).symm
    refine ⟨LinearEquiv.funCongrLeft ℝ ℝ f.extendSubtype, fun x y => ?_⟩
    unfold diagonal
    simp_rw [hf]
    exact Equiv.sum_comp f.extendSubtype (fun i => 2 * ((v i : ℤ) : ℝ) * (x i * y i))

end Diagonal

variable {m : ℕ}

private def splitSigns (s : PairSigns m) : Index m → ℤˣ := Sum.elim s s

private lemma count_splitSigns (s : PairSigns m) :
    countPos (splitSigns s) = 2 * positivePlanes s := by
  change _ = 2 * countPos s
  rw [countPos_sum, Fintype.sum_sum_type, countPos_sum, two_mul]
  rfl

private def splitPlanes (m : ℕ) : Planes m ≃ₗ[ℝ] Space m ℝ where
  toFun x := Sum.elim (fun i => (x i).re) (fun i => (x i).im)
  invFun x i := ⟨x (.inl i), x (.inr i)⟩
  left_inv x := by funext i; rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' a x := by funext i; cases i <;> simp [Complex.real_smul]

private lemma diagonal_splitPlanes (s : PairSigns m) (x y : Planes m) :
    diagonal (splitSigns s) (splitPlanes m x) (splitPlanes m y) = signed s x y := by
  rw [diagonal, Fintype.sum_sum_type, ← Finset.sum_add_distrib, signed]
  apply Finset.sum_congr rfl
  intro i _
  simp [splitSigns, splitPlanes, mul_add]

private def modelSigns (m : ℕ) (d : ℝˣ) : Index m → ℤˣ
  | .inl _ => 1
  | .inr none => if 0 < d.val then -1 else 1
  | .inr (some _) => -1

private lemma count_modelSigns (m : ℕ) (d : ℝˣ) :
    countPos (modelSigns m d) = positiveIndex m d := by
  rw [countPos_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  by_cases hd : 0 < d.val <;> simp [modelSigns, positiveIndex, hd] <;> omega

private def modelCoords (m : ℕ) (d : ℝˣ) : Space m ℝ ≃ₗ[ℝ] Space m ℝ :=
  let r := Real.sqrt |d.val|
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr d.ne_zero)).ne'
  { toFun := fun x => fun
      | .inl none => x (.inl none)
      | .inr none => r * x (.inr none)
      | .inl (some i) => (x (.inl (some i)) + x (.inr (some i))) / 2
      | .inr (some i) => (x (.inl (some i)) - x (.inr (some i))) / 2
    invFun := fun x => fun
      | .inl none => x (.inl none)
      | .inr none => x (.inr none) / r
      | .inl (some i) => x (.inl (some i)) + x (.inr (some i))
      | .inr (some i) => x (.inl (some i)) - x (.inr (some i))
    left_inv := by
      intro x
      funext i
      cases i <;> rename_i j <;> cases j <;> dsimp <;>
        first | exact mul_div_cancel_left₀ _ hr | ring
    right_inv := by
      intro x
      funext i
      cases i <;> rename_i j <;> cases j <;> dsimp <;>
        first | exact mul_div_cancel₀ _ hr | ring
    map_add' := by
      intro x y
      funext i
      cases i <;> rename_i j <;> cases j <;> simp <;> ring
    map_smul' := by
      intro a x
      funext i
      cases i <;> rename_i j <;> cases j <;> simp <;> ring }

private lemma diagonal_modelCoords (d : ℝˣ) (x y : Space m ℝ) :
    diagonal (modelSigns m d) (modelCoords m d x) (modelCoords m d y) = pairing m d x y := by
  rw [diagonal, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
    add_add_add_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [pairing, add_comm]
  congr 1
  · have hr := Real.sq_sqrt (abs_nonneg d.val)
    by_cases hd : 0 < d.val
    · rw [abs_of_pos hd] at hr
      simp [modelSigns, modelCoords, hd, abs_of_pos hd]
      linear_combination -2 * x (.inr none) * y (.inr none) * hr
    · rw [abs_of_nonpos (le_of_not_gt hd)] at hr
      simp [modelSigns, modelCoords, hd, abs_of_nonpos (le_of_not_gt hd)]
      linear_combination 2 * x (.inr none) * y (.inr none) * hr
  · apply Finset.sum_congr rfl
    intro i _
    simp [modelSigns, modelCoords]
    ring

private lemma chart_iff (d : ℝˣ) (s : PairSigns m) :
    Nonempty (Chart d s) ↔ 2 * positivePlanes s = positiveIndex m d := by
  rw [← count_splitSigns, ← count_modelSigns, ← diagonal_iff]
  constructor
  · rintro ⟨c⟩
    refine ⟨(modelCoords m d).symm.trans (c.coord.trans (splitPlanes m)), fun x y => ?_⟩
    simp only [LinearEquiv.trans_apply, diagonal_splitPlanes, c.isometry]
    rw [← diagonal_modelCoords, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨e, he⟩
    refine ⟨(modelCoords m d).trans (e.trans (splitPlanes m).symm), fun x y => ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [← diagonal_splitPlanes, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      he, diagonal_modelCoords]

private lemma index_even_iff (m : ℕ) (d : ℝˣ) :
    Even (positiveIndex m d) ↔ 0 < (-1 : ℝ) ^ (m + 1) * d.val := by
  rw [neg_one_pow_eq_ite, positiveIndex]
  rcases lt_or_gt_of_ne d.ne_zero with hd | hd
  · rw [ite_eq_right (not_lt.mpr hd.le)]
    change Even (m + 1 + 1) ↔ _
    rw [Nat.even_add_one]
    by_cases h : Even (m + 1) <;> simp [h, hd, not_lt.mpr hd.le]
  · by_cases h : Even (m + 1) <;> simp [h, hd, not_lt.mpr hd.le]

private lemma realize_count (k : ℕ) (hk : k ≤ m + 1) :
    ∃ s : PairSigns m, positivePlanes s = k := by
  have hk' : k ≤ (Finset.univ : Finset (Half m)).card := by simpa [Half] using hk
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq hk'
  refine ⟨fun i => if i ∈ t then 1 else -1, ?_⟩
  unfold positivePlanes
  refine (Fintype.card_of_subtype t ?_).trans ht
  intro i
  by_cases hi : i ∈ t <;> simp [hi]

end EllipticPlanes

open EllipticPlanes

/-- The ordered signature test and its signed discriminant criterion. -/
theorem realEllipticSignature : RealEllipticSignatureStatement := by
  intro m d
  refine ⟨chart_iff d, ?_⟩
  rw [← index_even_iff]
  constructor
  · rintro ⟨s, hs⟩
    rw [← (chart_iff d s).mp hs, two_mul]
    exact ⟨_, rfl⟩
  · rintro ⟨k, hk⟩
    have hle : k ≤ m + 1 := by
      unfold positiveIndex at hk
      split at hk <;> omega
    obtain ⟨s, hs⟩ := realize_count k hle
    exact ⟨s, (chart_iff d s).mpr (by rw [hs, two_mul, hk])⟩

end Langlands.Endoscopy.Real
