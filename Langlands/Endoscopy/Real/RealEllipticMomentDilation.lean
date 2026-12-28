import Langlands.Endoscopy.Real.RealEllipticGramCorrection
import Langlands.Endoscopy.Real.RealEllipticFrameProof

/-! # Orientation and dilation of the corrected moment rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.EllipticCorner

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticToral EllipticFiltration EllipticKilling EllipticClifford
  EllipticAxes EllipticSpin EllipticKernel Filter
open private EllipticFrame.det_sq from Langlands.Endoscopy.Real.RealEllipticFrameProof
open private grade_real from Langlands.Endoscopy.Real.RealEllipticMomentRows

variable {m : ℕ} {k : Fin m → ℝ} {Q : Mat m} {s : PairSigns m}

private theorem flip_swap (i : Index m) : flip m i.swap = (flip m i).swap := by
  rcases i with (_ | i) | (_ | i) <;> simp [EllipticKernel.flip,Equiv.swap_apply_def]

private theorem flip_frequency (k : Fin m → ℝ) (i : Index m) : frequency k (flip m i) = frequency k i := by
  rcases i with (_ | i) | (_ | i) <;> simp [EllipticKernel.flip,Equiv.swap_apply_def,frequency,extend]

private theorem flip_columns (hc : Columns s Q) : Columns s (Q.submatrix id (flip m)) := by
  intro j i
  cases i with
  | some i => simpa [EllipticKernel.flip,Equiv.swap_apply_def] using hc j (some i)
  | none =>
    unfold Columns at hc
    simp only [Matrix.submatrix_apply,id_eq,EllipticKernel.flip,Equiv.swap_apply_left,
      Equiv.swap_apply_right, hc, EllipticAlignment.twice_real, star_mul, star_star]
    rcases Int.units_eq_one_or (s none) with h|h <;> simp [h]

private theorem flip_isometry (hq : EllipticFiltration.Isometry Q) :
    EllipticFiltration.Isometry (Q.submatrix id (flip m)) := by
  intro i j
  simpa only [Matrix.submatrix_apply,id_eq,← flip_swap,(flip m).injective.eq_iff] using hq (flip m i) (flip m j)

private theorem flip_form (k : Fin m → ℝ) (Q : Mat m) :
    frequencyForm k (Q.submatrix id (flip m)) = frequencyForm k Q := by
  ext i j
  rw [frequencyForm,frequencyForm,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,pairedTranspose,
    Matrix.of_apply,Matrix.submatrix_apply,id_eq]
  exact Fintype.sum_equiv (flip m) _ _ (fun a => by rw [flip_frequency,flip_swap])

theorem exists_special_moment (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    ∃ Q : Mat m, Columns (alternating m) Q ∧ EllipticFiltration.Isometry Q ∧ Q.det = 1 ∧
      ∀ i j, grade i < grade j → frequencyForm k Q i j = matrix (nilpotent m) i j := by
  obtain ⟨Q,hc,hq,ht⟩ := exists_moment_isometry ha hp
  rcases sq_eq_one_iff.mp (EllipticFrame.det_sq hq) with hd | hd
  · exact ⟨Q,hc,hq,hd,ht⟩
  refine ⟨_,flip_columns hc,flip_isometry hq,?_,by rw [flip_form]; exact ht⟩
  rw [Matrix.det_permute',show (flip m).sign = -1 from Equiv.Perm.sign_swap (by simp),hd]
  simp

/-- Row scaling by the real parameter raised to the signed grade. -/
def stretch (m : ℕ) (t : ℝ) : Mat m := Matrix.diagonal fun i => (t : ℂ)^grade i

variable {t : ℝ}

theorem Columns.stretch (hc : Columns s Q) (t : ℝ) : Columns s (stretch m t * Q) := by
  apply hc.mul
  intro i j
  by_cases h : i = j
  · subst j; simp [EllipticCorner.stretch,grade_real]
  simp [EllipticCorner.stretch,h]

theorem stretch_det (m : ℕ) (ht : t ≠ 0) : (stretch m t).det = 1 := by
  rw [stretch,Matrix.det_diagonal,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [EllipticFiltration.grade,EllipticFiltration.grade, ← zpow_add₀ (by exact_mod_cast ht : (t : ℂ) ≠ 0),
    add_neg_cancel,zpow_zero]

theorem stretch_isometry (ht : t ≠ 0) (hq : EllipticFiltration.Isometry Q) :
    EllipticFiltration.Isometry (stretch m t * Q) := by
  intro i j
  rw [← hq i j]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [stretch,Matrix.diagonal_mul,Matrix.diagonal_mul,grade_swap,mul_mul_mul_comm,
    ← zpow_add₀ (by exact_mod_cast ht : (t : ℂ) ≠ 0), add_neg_cancel,zpow_zero,one_mul]

theorem stretch_form (ht : t ≠ 0) (k : Fin m → ℝ) (Q : Mat m) (i j : Index m) :
    (t : ℂ) * frequencyForm k (stretch m t * Q) i j =
      (t : ℂ)^(grade i - grade j + 1) * frequencyForm k Q i j := by
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have h : frequencyForm k (stretch m t * Q) = stretch m t * frequencyForm k Q * pairedTranspose (stretch m t) := by
    rw [frequencyForm,pairedTranspose_mul,frequencyForm]
    simp only [mul_assoc]
  have hs : pairedTranspose (stretch m t) = Matrix.diagonal (fun a => (t : ℂ)^(-grade a)) := by
    ext a b
    have he : b.swap = a.swap ↔ a = b := by
      constructor
      · intro he'; simpa using congrArg Sum.swap he'.symm
      · rintro rfl; rfl
    by_cases hab : a = b
    · subst b; simp [pairedTranspose,stretch,grade_swap]
    simp [pairedTranspose,stretch,Matrix.diagonal_apply,he,hab]
  rw [h,hs,stretch,Matrix.mul_diagonal,Matrix.diagonal_mul,sub_eq_add_neg,zpow_add₀ hn,
    zpow_add₀ hn,zpow_one]
  ring

theorem stretch_limit (hf : ∀ i j, grade i < grade j → frequencyForm k Q i j = matrix (nilpotent m) i j)
    {c : ℕ → ℝ} (hc : ∀ n, c n ≠ 0) (hl : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => (c n : ℂ) • frequencyForm k (stretch m (c n) * Q)) atTop
      (𝓝 (matrix (nilpotent m))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, stretch_form (hc _)]
  rcases lt_or_ge (grade i) (grade j) with h | h
  · rw [← hf i j h]
    by_cases he : grade j - grade i = 1
    · simp only [show grade i - grade j + 1 = 0 by omega,zpow_zero,one_mul]
      exact tendsto_const_nhds
    have hz := (hf i j h).trans (nilpotent_zero_below i j he)
    simp only [hz,mul_zero]; exact tendsto_const_nhds
  · have hpos : 0 < grade i - grade j + 1 := by omega
    obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hn : r ≠ 0 := by omega
    have lt : Tendsto (fun n => (c n : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hl
    rw [nilpotent_zero_below i j (by omega)]
    simpa only [hr,zpow_natCast,zero_pow hn,zero_mul] using (lt.pow r).mul_const (frequencyForm k Q i j)

end Langlands.Endoscopy.Real.EllipticCorner
