import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoLowestVector
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoDiskCoefficients

/-!
# Fourier coefficients of the lowest weight vector along the left rotations

For `E = lowestVector t (k' + 1)` and `y = Im z > 0`, the function `θ ↦ E(r(θ) iw z)` has the
binomial Fourier expansion `y^{t+k/2} (1 + w)^k ∑ⱼ C(j+k-1, j) (-w)ʲ e^{i(k+2j)θ}` with
`k = k' + 1` and `w = (1 + iz)/(1 - iz)`. This module computes its Fourier coefficients of weight
`k + 2j`, those of `θ ↦ E(r(θ) ε iw z)` of weight `-(k + 2j)` with `ε = diag(-1, 1)`, and the
vanishing of the coefficients on the other side. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator Nat
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
open Langlands.NormalizedIntertwining.Archimedean.GLTwoDisk

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => Langlands.GeneralLinear 2 ℝ

/-! ## Integrals over the circle -/

theorem integral_exp_int_mul (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * I) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 :=
  by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Langlands.Archimedean.RealBlockFourierFinite.integral_exp_int_mul n

/-- The Fourier coefficient of weight `k + 2j` of `(2e^{iθ})^k / (a e^{2iθ} + b)^k` for
`|a| < |b|`, from the binomial series. -/
theorem integral_lowest_mode {a b : ℂ} (hab : ‖a‖ < ‖b‖) (k' j : ℕ) (n : ℤ)
    (hn : n = ((k' + 1 + 2 * j : ℕ) : ℤ)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      (2 * Complex.exp (θ * I)) ^ (k' + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ (k' + 1) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((2 / b) ^ (k' + 1) * ((j + k').choose k' : ℂ) * (-(a / b)) ^ j) := by
  have hb : b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hab
    exact (not_lt.mpr (norm_nonneg a)) hab
  set q : ℂ := -(a / b) with hqdef
  have hq : ‖q‖ < 1 := by
    rw [hqdef, norm_neg, norm_div, div_lt_one (norm_pos_iff.mpr hb)]
    exact hab
  set c : ℂ := (2 / b) ^ (k' + 1) with hcdef
  set F : ℕ → ℝ → ℂ := fun m θ =>
    c * ((m + k').choose k' : ℂ) * q ^ m *
      Complex.exp (((2 * ((m : ℤ) - j) : ℤ) : ℂ) * (θ : ℂ) * I) with hFdef
  have hnormexp : ∀ (p : ℤ) (θ : ℝ), ‖Complex.exp ((p : ℂ) * (θ : ℂ) * I)‖ = 1 := by
    intro p θ
    rw [Complex.norm_exp]
    simp
  have hlim : ∀ θ : ℝ, HasSum (fun m => F m θ)
      ((2 * Complex.exp (θ * I)) ^ (k' + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ (k' + 1) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * I))) := by
    intro θ
    set e := Complex.exp (θ * I) with he
    have he1 : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    have hr : ‖q * e ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow, he1, one_pow, mul_one]
      exact hq
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one k' hr).mul_left
      (c * Complex.exp (-(((2 * j : ℕ) : ℂ) * (θ : ℂ) * I)))
    have hden : a * e ^ 2 + b = b * (1 - q * e ^ 2) := by
      rw [hqdef]
      field_simp
      ring
    have hne : 1 - q * e ^ 2 ≠ 0 := by
      intro h0
      have h1 : q * e ^ 2 = 1 := by linear_combination -h0
      rw [h1, norm_one] at hr
      exact lt_irrefl _ hr
    convert h using 1
    · funext m
      simp only [hFdef]
      have h2 : Complex.exp (((2 * ((m : ℤ) - j) : ℤ) : ℂ) * (θ : ℂ) * I) =
          Complex.exp (-(((2 * j : ℕ) : ℂ) * (θ : ℂ) * I)) * e ^ (2 * m) := by
        rw [he, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h2, mul_pow, ← pow_mul]
      ring
    · have hek : e ^ (k' + 1) * Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
          Complex.exp (-(((2 * j : ℕ) : ℂ) * (θ : ℂ) * I)) := by
        rw [he, ← Complex.exp_nat_mul, ← Complex.exp_add, hn]
        congr 1
        push_cast
        ring
      rw [hden, hcdef, mul_pow, mul_pow, div_pow, ← hek]
      field_simp
  have hsum : Summable (fun m : ℕ => ‖c‖ * ((m + k').choose k' : ℝ) * ‖q‖ ^ m) := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k' (r := ‖q‖)
      (by rwa [norm_norm])
    exact (h.summable.mul_left ‖c‖).congr (fun m => by ring)
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * Real.pi) (F := F)
    (fun m (_ : ℝ) => ‖c‖ * ((m + k').choose k' : ℝ) * ‖q‖ ^ m)
    (fun m => (by simp only [hFdef]; fun_prop : Continuous (F m)).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun θ _ => by
      simp only [hFdef, norm_mul, norm_pow, hnormexp, Complex.norm_natCast, mul_one, le_refl])
    (Filter.Eventually.of_forall fun θ _ => hsum)
    (by exact intervalIntegrable_const)
    (Filter.Eventually.of_forall fun θ _ => hlim θ)
  have hval : ∀ m, ∫ θ in (0 : ℝ)..2 * Real.pi, F m θ =
      if m = j then ((2 * Real.pi : ℝ) : ℂ) * (c * ((j + k').choose k' : ℂ) * q ^ j)
      else 0 := by
    intro m
    simp only [hFdef, intervalIntegral.integral_const_mul, integral_exp_int_mul]
    by_cases hm : m = j
    · subst hm
      simp only [sub_self, mul_zero, ite_true]
      ring
    · have h2 : (2 * ((m : ℤ) - j)) ≠ 0 := by omega
      simp [h2, hm]
  simp only [hval] at hs
  exact hs.unique (hasSum_ite_eq j _)

/-- The mirrored coefficient, of weight `-(k + 2j)`, of
`(2e^{-iθ})^k / (a e^{-2iθ} + b)^k`. -/
theorem integral_lowest_mode_neg {a b : ℂ} (hab : ‖a‖ < ‖b‖) (k' j : ℕ) (n : ℤ)
    (hn : n = -((k' + 1 + 2 * j : ℕ) : ℤ)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      (2 * Complex.exp (-(θ * I))) ^ (k' + 1) /
        (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ (k' + 1) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((2 / b) ^ (k' + 1) * ((j + k').choose k' : ℂ) * (-(a / b)) ^ j) := by
  set K : ℕ := k' + 1 + 2 * j
  set H : ℂ → ℂ := fun u => (2 * u) ^ (k' + 1) / (a * u ^ 2 + b) ^ (k' + 1) * (u ^ K)⁻¹
    with hH
  set G : ℝ → ℂ := fun θ => H (Complex.exp (θ * I)) with hG
  have hGper : Function.Periodic G (2 * Real.pi) := by
    intro θ
    have h := Complex.exp_mul_I_periodic (θ : ℂ)
    simp only at h
    simp only [hG]
    push_cast
    rw [h]
  have hpos : ∀ θ : ℝ, G θ =
      (2 * Complex.exp (θ * I)) ^ (k' + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ (k' + 1) *
        Complex.exp (-(((K : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    intro θ
    simp only [hG, hH]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hneg : ∀ θ : ℝ,
      (2 * Complex.exp (-(θ * I))) ^ (k' + 1) /
        (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ (k' + 1) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) = G (-θ) := by
    intro θ
    simp only [hG, hH]
    have e1 : Complex.exp (((-θ : ℝ) : ℂ) * I) = Complex.exp (-(θ * I)) := by
      push_cast
      ring_nf
    rw [e1]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, hn]
    congr 1
    push_cast
    ring
  simp only [hneg]
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  have h2 := hGper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_add_cancel, zero_add] at h2
  rw [h2]
  simp only [hpos]
  exact integral_lowest_mode hab k' j K rfl

/-! ## The matrices `iw z` and `ε iw z` -/

theorem bottomEntry_iw {z : ℂ} (hz : z.im ≠ 0) : bottomEntry ((iw z : GL2) : M2) = 1 := by
  rw [coe_iw hz, iwMat_eq]
  simp [bottomEntry]

theorem topEntry_iw {z : ℂ} (hz : z.im ≠ 0) : topEntry ((iw z : GL2) : M2) = -z := by
  rw [coe_iw hz, iwMat_eq]
  apply Complex.ext <;> simp [topEntry]

theorem det_iw {z : ℂ} (hz : z.im ≠ 0) : ((iw z : GL2) : M2).det = z.im := by
  rw [coe_iw hz, iwMat_eq, Matrix.det_fin_two_of]
  ring

theorem detFactor_iw {z : ℂ} (hz : 0 < z.im) (t : ℂ) (k : ℕ) :
    detFactor t k ((iw z : GL2) : M2) = (z.im : ℂ) ^ (t + (k : ℂ) / 2) := by
  rw [detFactor, det_iw hz.ne', abs_of_pos hz]
  have hy : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hy]
  congr 1
  ring

/-- The matrix `ε = diag(-1, 1)`. -/
def epsUnit : GL2 :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem coe_epsUnit : ((epsUnit : GL2) : M2) = !![-1, 0; 0, 1] := rfl

theorem epsUnit_mul_self : epsUnit * epsUnit = 1 := by
  ext i j
  rw [Units.val_mul, coe_epsUnit]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_epsUnit_mul (g : GL2) : ((epsUnit * g : GL2) : M2).det = -(g : M2).det := by
  rw [Units.val_mul, Matrix.det_mul, coe_epsUnit, Matrix.det_fin_two_of]
  ring

theorem bottomEntry_eps_iw {z : ℂ} (hz : z.im ≠ 0) :
    bottomEntry ((epsUnit * iw z : GL2) : M2) = 1 := by
  rw [Units.val_mul, coe_epsUnit, coe_iw hz, iwMat_eq]
  simp [bottomEntry, Matrix.mul_apply, Fin.sum_univ_two]

theorem topEntry_eps_iw {z : ℂ} (hz : z.im ≠ 0) :
    topEntry ((epsUnit * iw z : GL2) : M2) = z := by
  rw [Units.val_mul, coe_epsUnit, coe_iw hz, iwMat_eq]
  apply Complex.ext <;> simp [topEntry, Matrix.mul_apply, Fin.sum_univ_two]

theorem detFactor_eps_iw {z : ℂ} (hz : 0 < z.im) (t : ℂ) (k : ℕ) :
    detFactor t k ((epsUnit * iw z : GL2) : M2) = (-1) ^ k * (z.im : ℂ) ^ (t + (k : ℂ) / 2) := by
  rw [detFactor, det_epsUnit_mul, det_iw hz.ne', abs_neg, abs_of_pos hz]
  have hy : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have e : (((-z.im : ℝ) : ℂ)) ^ k = (-1) ^ k * ((z.im : ℝ) : ℂ) ^ k := by
    push_cast
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [e, ← Complex.cpow_natCast ((z.im : ℝ) : ℂ), mul_left_comm, ← Complex.cpow_add _ _ hy]
  congr 2
  ring

/-! ## Fourier coefficients of `E` -/

theorem norm_one_add_I_mul_lt {z : ℂ} (hz : 0 < z.im) : ‖1 + I * z‖ < ‖1 - I * z‖ := by
  have hne := one_sub_I_mul_ne_zero hz
  have h := norm_cayleyInv_lt hz
  rwa [cayleyInv, norm_div, div_lt_one (norm_pos_iff.mpr hne)] at h

/-- The Fourier coefficient of weight `k + 2j` of `θ ↦ E(r(θ) iw z)`. -/
theorem blockFourierCoefficient_lowestVector_iw (t : ℂ) (k' j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    blockFourierCoefficient 2 0 ((k' + 1 + 2 * j : ℕ) : ℤ) (lowestVector t (k' + 1)) (iw z) =
      ((2 * Real.pi : ℝ) : ℂ) * ((z.im : ℂ) ^ (t + ((k' + 1 : ℕ) : ℂ) / 2) *
        (1 + cayleyInv z) ^ (k' + 1) * (((j + k').choose k' : ℂ) * (-cayleyInv z) ^ j)) := by
  have hab : ‖bottomEntry ((iw z : GL2) : M2) - I * topEntry ((iw z : GL2) : M2)‖ <
      ‖bottomEntry ((iw z : GL2) : M2) + I * topEntry ((iw z : GL2) : M2)‖ := by
    rw [bottomEntry_iw hz.ne', topEntry_iw hz.ne']
    have e1 : (1 : ℂ) + I * -z = 1 - I * z := by ring
    have e2 : (1 : ℂ) - I * -z = 1 + I * z := by ring
    rw [e1, e2]
    exact norm_one_add_I_mul_lt hz
  unfold blockFourierCoefficient
  simp only [lowestVector_rot_mul, mul_assoc (detFactor _ _ _),
    intervalIntegral.integral_const_mul]
  rw [integral_lowest_mode hab k' j _ rfl, detFactor_iw hz, bottomEntry_iw hz.ne',
    topEntry_iw hz.ne']
  have e1 : (1 : ℂ) + I * -z = 1 - I * z := by ring
  have e2 : (1 : ℂ) - I * -z = 1 + I * z := by ring
  rw [e1, e2, ← one_add_cayleyInv hz]
  have e3 : (1 + I * z) / (1 - I * z) = cayleyInv z := rfl
  rw [e3]
  ring

/-- The Fourier coefficient of weight `-(k + 2j)` of `θ ↦ E(r(θ) ε iw z)`. -/
theorem blockFourierCoefficient_lowestVector_eps_iw (t : ℂ) (k' j : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    blockFourierCoefficient 2 0 (-((k' + 1 + 2 * j : ℕ) : ℤ)) (lowestVector t (k' + 1))
        (epsUnit * iw z) =
      ((2 * Real.pi : ℝ) : ℂ) * ((-1) ^ (k' + 1) * (z.im : ℂ) ^ (t + ((k' + 1 : ℕ) : ℂ) / 2) *
        (1 + cayleyInv z) ^ (k' + 1) * (((j + k').choose k' : ℂ) * (-cayleyInv z) ^ j)) := by
  have hab : ‖bottomEntry ((epsUnit * iw z : GL2) : M2) +
        I * topEntry ((epsUnit * iw z : GL2) : M2)‖ <
      ‖bottomEntry ((epsUnit * iw z : GL2) : M2) -
        I * topEntry ((epsUnit * iw z : GL2) : M2)‖ := by
    rw [bottomEntry_eps_iw hz.ne', topEntry_eps_iw hz.ne']
    exact norm_one_add_I_mul_lt hz
  unfold blockFourierCoefficient
  simp only [lowestVector_rot_mul', mul_assoc (detFactor _ _ _),
    intervalIntegral.integral_const_mul]
  rw [integral_lowest_mode_neg hab k' j _ rfl, detFactor_eps_iw hz, bottomEntry_eps_iw hz.ne',
    topEntry_eps_iw hz.ne', ← one_add_cayleyInv hz]
  have e3 : (1 + I * z) / (1 - I * z) = cayleyInv z := rfl
  rw [e3]
  ring

/-- For `det g > 0` the Fourier coefficients of `θ ↦ E(r(θ) g)` of weight `n < k` vanish. -/
theorem blockFourierCoefficient_lowestVector_of_det_pos (t : ℂ) (k : ℕ) (n : ℤ) (hn : n < k)
    (g : GL2) (hg : 0 < (g : M2).det) :
    blockFourierCoefficient 2 0 n (lowestVector t k) g = 0 := by
  have hd := normSq_sub_normSq (g : M2)
  have hlt : ‖bottomEntry (g : M2) - I * topEntry (g : M2)‖ <
      ‖bottomEntry (g : M2) + I * topEntry (g : M2)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    linarith
  unfold blockFourierCoefficient
  simp only [lowestVector_rot_mul, mul_assoc (detFactor _ _ _),
    intervalIntegral.integral_const_mul]
  rw [integral_coeff_eq_zero hlt k n hn, mul_zero]

/-- For `det g < 0` the Fourier coefficients of `θ ↦ E(r(θ) g)` of weight `n > -k` vanish. -/
theorem blockFourierCoefficient_lowestVector_of_det_neg (t : ℂ) (k : ℕ) (n : ℤ)
    (hn : -(k : ℤ) < n) (g : GL2) (hg : (g : M2).det < 0) :
    blockFourierCoefficient 2 0 n (lowestVector t k) g = 0 := by
  have hd := normSq_sub_normSq (g : M2)
  have hlt : ‖bottomEntry (g : M2) + I * topEntry (g : M2)‖ <
      ‖bottomEntry (g : M2) - I * topEntry (g : M2)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    linarith
  unfold blockFourierCoefficient
  simp only [lowestVector_rot_mul', mul_assoc (detFactor _ _ _),
    intervalIntegral.integral_const_mul]
  rw [integral_coeff_neg_eq_zero hlt k n hn, mul_zero]

end Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion
