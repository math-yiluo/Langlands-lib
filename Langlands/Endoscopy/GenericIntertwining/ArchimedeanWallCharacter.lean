import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSpectrum

/-! # Changing the additive character on an archimedean wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean

namespace WallBlock

/-- Use the standard additive character and its standard epsilon measure. -/
def standard : WallBlock → WallBlock
  | .real _ _ _ X => .real 1 1 one_pos X
  | .complex _ _ _ X => .complex 1 1 one_pos X

/-- Ratio of the self-dual volumes for the given character and the standard one. -/
def volumeRatio : WallBlock → ℝ
  | .real a _ _ X => Real.sqrt |a.val| ^ realRank X.blocks
  | .complex a _ _ X => ‖a.val‖ ^ X.blocks.length

variable (b : WallBlock)

theorem volumeRatio_pos : 0 < b.volumeRatio := by
  cases b with
  | real a => exact pow_pos (Real.sqrt_pos.mpr (abs_pos.mpr a.ne_zero)) _
  | complex a => exact pow_pos (norm_pos_iff.mpr a.ne_zero) _

theorem dual_volumeRatio : b.dual.volumeRatio = b.volumeRatio := by
  cases b with
  | real a c hc X =>
    have h : realRank X.dual.blocks = realRank X.blocks := realRank_dual _
    simp only [dual, volumeRatio, h]
  | complex a c hc X =>
    have h : X.dual.blocks.length = X.blocks.length := List.length_map _
    simp only [dual, volumeRatio, h]

theorem standard_dual : b.dual.standard = b.standard.dual := by cases b <;> rfl

private theorem sqrt_mul_halfScale {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r : ℂ) * halfScale r = 1 := by
  have he : halfScale r = ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hr.le]
    simp [halfScale]
  rw [he, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', Complex.ofReal_one]

theorem arthur_standard (w : ℂ) :
    (b.volumeRatio : ℂ) * arthur b.grade w = arthur b.standard.grade w := by
  cases b with
  | real a c hc X =>
    simp only [volumeRatio, grade, standard, RealBlocks.arthur_eq, Complex.ofReal_pow,
      ← mul_assoc, ← mul_pow, sqrt_mul_halfScale (abs_pos.mpr a.ne_zero)]
    simp [halfScale]
  | complex a c hc X =>
    have h : (‖a.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
    simp only [volumeRatio, grade, standard, ComplexBlocks.arthur_eq, Complex.ofReal_pow,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h]
    simp

theorem density_standard (w : ℂ) :
    (b.volumeRatio : ℂ) ^ 2 * b.density w = b.standard.density w := by
  cases b with
  | real a c hc X =>
    have h : ((|a.val| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
    have he : (↑(Real.sqrt |a.val| ^ realRank X.blocks) : ℂ) ^ 2 =
        ((|a.val| : ℝ) : ℂ) ^ realRank X.blocks := by
      rw [← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (abs_nonneg _),
        Complex.ofReal_pow]
    simp only [volumeRatio, density, standard, RealBlocks.density, he,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h]
    simp
  | complex a c hc X =>
    have h : (‖a.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
    simp only [volumeRatio, density, standard, ComplexBlocks.density, Complex.ofReal_pow,
      ← pow_mul, Nat.mul_comm X.blocks.length 2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h]
    simp

end WallBlock

namespace WallSpectrum

variable (S : WallSpectrum)

/-- Standardize each additive character, retaining all the Weil blocks and grades. -/
def standard : WallSpectrum := ⟨S.terms.map fun x => (x.1, x.2.standard)⟩

def volumeRatio : ℝ := (S.terms.map fun x => x.2.volumeRatio).prod

theorem volumeRatio_pos : 0 < S.volumeRatio := by
  obtain ⟨xs⟩ := S
  induction xs with
  | nil => exact one_pos
  | cons x xs ih => exact mul_pos x.2.volumeRatio_pos ih

theorem forward_standard (z : ℂ) :
    (S.volumeRatio : ℂ) * S.forward z = S.standard.forward z := by
  obtain ⟨xs⟩ := S
  induction xs with
  | nil => simp [volumeRatio, forward, standard]
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    let D : WallSpectrum := ⟨xs⟩
    change ((b.volumeRatio * D.volumeRatio : ℝ) : ℂ) * (arthur b.grade (i.val * z) * D.forward z) =
      arthur b.standard.grade (i.val * z) * D.standard.forward z
    rw [Complex.ofReal_mul, mul_mul_mul_comm, b.arthur_standard, ih]

theorem backward_standard (z : ℂ) :
    (S.volumeRatio : ℂ) * S.backward z = S.standard.backward z := by
  have h : S.dual.volumeRatio = S.volumeRatio := by
    simp [volumeRatio, dual, List.map_map, Function.comp_def, WallBlock.dual_volumeRatio]
  have h' : S.dual.standard = S.standard.dual := by
    simp [standard, dual, List.map_map, Function.comp_def, WallBlock.standard_dual]
  rw [backward, backward, ← h, S.dual.forward_standard, h']

theorem density_standard (z : ℂ) :
    (S.volumeRatio : ℂ) ^ 2 * S.density z = S.standard.density z := by
  obtain ⟨xs⟩ := S
  induction xs with
  | nil => simp [volumeRatio, density, standard]
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    let D : WallSpectrum := ⟨xs⟩
    change ((b.volumeRatio * D.volumeRatio : ℝ) : ℂ) ^ 2 * (b.density (i.val * z) * D.density z) =
      b.standard.density (i.val * z) * D.standard.density z
    rw [Complex.ofReal_mul, mul_pow, mul_mul_mul_comm, b.density_standard, ih]

theorem density_inv (z : ℂ) :
    (S.density z)⁻¹ = (S.volumeRatio : ℂ) ^ 2 * (S.standard.density z)⁻¹ := by
  have hr := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr S.volumeRatio_pos.ne')
  rw [← S.density_standard, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

/-- Number of real coordinates, with an induced block counted twice. -/
def realDimension (xs : List (ℕ+ × RealBlocks)) : ℕ :=
  (xs.map fun x => realRank x.2.blocks).sum

/-- Number of complex coordinates. -/
def complexDimension (xs : List (ℕ+ × ComplexBlocks)) : ℕ :=
  (xs.map fun x => x.2.blocks.length).sum

theorem real_volumeRatio (a : ℝˣ) (c : NNReal) (hc : 0 < c) (xs : List (ℕ+ × RealBlocks)) :
    (real a c hc xs).volumeRatio = Real.sqrt |a.val| ^ realDimension xs := by
  induction xs with
  | nil => simp [real, volumeRatio, realDimension]
  | cons x xs ih =>
    change Real.sqrt |a.val| ^ realRank x.2.blocks * (real a c hc xs).volumeRatio =
      Real.sqrt |a.val| ^ (realRank x.2.blocks + realDimension xs)
    rw [ih, pow_add]

theorem complex_volumeRatio (a : ℂˣ) (c : NNReal) (hc : 0 < c) (xs : List (ℕ+ × ComplexBlocks)) :
    (complex a c hc xs).volumeRatio = ‖a.val‖ ^ complexDimension xs := by
  induction xs with
  | nil => simp [complex, volumeRatio, complexDimension]
  | cons x xs ih =>
    change ‖a.val‖ ^ x.2.blocks.length * (complex a c hc xs).volumeRatio =
      ‖a.val‖ ^ (x.2.blocks.length + complexDimension xs)
    rw [ih, pow_add]

end WallSpectrum

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
