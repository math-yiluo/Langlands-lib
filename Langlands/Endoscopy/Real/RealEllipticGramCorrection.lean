import Langlands.Endoscopy.Real.RealEllipticMomentLeading
import Langlands.Endoscopy.Real.RealEllipticSignedOrbit

/-! # Finite correction of the Gram matrix in the paired filtration -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticCorner

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticToral EllipticFiltration EllipticKilling EllipticClifford
open private EllipticClifford.swap_realIndex from Langlands.Endoscopy.Real.RealEllipticSignedOrbit

variable {m : ℕ} {k : Fin m → ℝ} {Q : Mat m} {s : PairSigns m}

/-- Subtract half the Gram defect from the identity. -/
def correction (Q : Mat m) : Mat m := 1 - (2 : ℂ)⁻¹ • (gram Q - 1)

theorem Columns.gram_real (h : Columns s Q) (i j : Index m) :
    star (gram Q (realIndex m i) (realIndex m j)) = gram Q i j := by
  unfold Columns at h
  rw [gram, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pairedTranspose, Matrix.of_apply, Sum.swap_inl, Sum.swap_inr,
    EllipticClifford.swap_realIndex, h, EllipticAlignment.twice_real, star_add, star_mul,
    star_star, star_intCast]
  ring

theorem Columns.correct (h : Columns s Q) : Columns s (correction Q * Q) := by
  apply h.mul
  intro i j
  simp [correction, Matrix.one_apply, h.gram_real]

private theorem gram_transpose (Q : Mat m) : pairedTranspose (gram Q) = gram Q := by
  have h : pairedTranspose (pairedTranspose Q) = Q := by ext; simp [pairedTranspose]
  rw [gram,pairedTranspose_mul,h]

theorem pairedTranspose_correction (Q : Mat m) : pairedTranspose (correction Q) = correction Q := by
  ext i j
  have he : gram Q j.swap i.swap = gram Q i j := congrArg (fun A : Mat m => A i j) (gram_transpose Q)
  have hs : j.swap = i.swap ↔ i = j := by
    constructor
    · intro h; simpa using congrArg Sum.swap h.symm
    · rintro rfl; rfl
  simp [pairedTranspose,correction,Matrix.one_apply,hs,he]

private theorem gram_step (Q : Mat m) :
    let D := (2 : ℂ)⁻¹ • (gram Q - 1)
    gram (correction Q * Q) - 1 = D*D*D + D*D*D - D*D - D*D - D*D := by
  intro D
  have he : gram Q = 1 + D + D := by
    rw [add_assoc,show D + D = gram Q - 1 by
      unfold D
      rw [← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]]
    abel
  have h : gram (correction Q * Q) = correction Q * gram Q * correction Q := by
    rw [gram,pairedTranspose_mul,pairedTranspose_correction,gram]
    simp only [mul_assoc]
  rw [h,he]
  change (1-D) * (1+D+D) * (1-D) - 1 = _
  noncomm_ring

theorem gram_step_bound {p : ℤ} (hp : 1 ≤ p) (hq : AtLeast grade p (gram Q - 1)) :
    AtLeast grade (p+p) (gram (correction Q * Q) - 1) := by
  let D := (2 : ℂ)⁻¹ • (gram Q - 1)
  have hd : AtLeast grade p D := by
    intro i j h
    simp only [D,Matrix.smul_apply,hq i j h,smul_zero]
  rw [gram_step]
  intro i j h
  have h₂ := hd.mul hd i j h
  have h₃ := (hd.mul hd).mul hd i j (by omega)
  unfold D at h₂ h₃
  simp only [Matrix.sub_apply,Matrix.add_apply,h₂,h₃,add_zero,sub_zero]

theorem correction_raises (hq : Raises grade (gram Q)) : Raises grade (correction Q) := by
  intro i j h
  have hz := hq i j h
  simp only [correction,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hz ⊢
  rw [hz]; ring

theorem frequencyForm_correct (hq : Raises grade (gram Q))
    (ht : ∀ i j, grade i < grade j → frequencyForm k Q i j = matrix (nilpotent m) i j)
    (i j : Index m) (h : grade i < grade j) :
    frequencyForm k (correction Q * Q) i j = matrix (nilpotent m) i j := by
  have hf : AtLeast grade (-1) (frequencyForm k Q) := by
    intro a b hb
    rw [ht a b (by omega),nilpotent_zero_below a b (by omega)]
  have hu := correction_raises hq
  have he : frequencyForm k (correction Q * Q) = correction Q * frequencyForm k Q * correction Q := by
    rw [frequencyForm,pairedTranspose_mul,pairedTranspose_correction,frequencyForm]
    simp only [mul_assoc]
  rw [he,← ht i j h]
  rcases lt_or_eq_of_le (show grade i - grade j ≤ -1 by omega) with hl | heq
  · have hb := (hu.weak.mul hf).mul hu.weak
    rw [hb i j (by omega), hf i j hl]
  · exact section_entry hu hu hf heq

private theorem approximate (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (n : ℕ) :
    ∃ Q : Mat m, Columns (alternating m) Q ∧ AtLeast grade ((n : ℤ)+1) (gram Q - 1) ∧
      ∀ i j, grade i < grade j → frequencyForm k Q i j = matrix (nilpotent m) i j := by
  induction n with
  | zero =>
    exact ⟨momentMatrix k,momentMatrix_columns k,by simpa [Raises] using gram_raises ha hp,
      frequencyForm_leading ha hp⟩
  | succ n ih =>
    obtain ⟨Q,hc,hq,ht⟩ := ih
    have hr : Raises grade (gram Q) := fun i j h => hq i j (by omega)
    refine ⟨correction Q * Q,hc.correct,?_,frequencyForm_correct hr ht⟩
    intro i j h
    exact gram_step_bound (by omega) hq i j (by omega)

theorem isometry_of_gram (h : gram Q = 1) : EllipticFiltration.Isometry Q := by
  have he : pairedTranspose Q * Q = 1 := mul_eq_one_comm.mp h
  intro i j
  have he' := congrArg (fun A : Mat m => A j.swap i) he
  simp only [Matrix.mul_apply,pairedTranspose,Matrix.of_apply,Sum.swap_swap,Matrix.one_apply] at he'
  have hs : j.swap = i ↔ i.swap = j := by
    constructor <;> intro h <;> simpa using congrArg Sum.swap h.symm
  simpa only [hs,mul_comm] using he'

theorem exists_moment_isometry (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    ∃ Q : Mat m, Columns (alternating m) Q ∧ EllipticFiltration.Isometry Q ∧
      ∀ i j, grade i < grade j → frequencyForm k Q i j = matrix (nilpotent m) i j := by
  obtain ⟨Q,hc,hg,ht⟩ := approximate ha hp (2*m)
  refine ⟨Q,hc,isometry_of_gram ?_,ht⟩
  apply sub_eq_zero.mp
  ext i j
  exact hg i j (by have := grade_range i; have := grade_range j; omega)

end Langlands.Endoscopy.Real.EllipticCorner
