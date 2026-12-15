import Langlands.Covering.KazhdanPatterson.KPArchRadial
import Langlands.Representation.Archimedean.KIntegralInvariance
import Langlands.Representation.Archimedean.ComplexKIntegralInvariance

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator Manifold ContDiff Real

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.GeneralLinear Langlands.Archimedean
open RealPrincipalSeriesDuality ComplexKIntegralInvariance

variable {𝕜 : Type} [RCLike 𝕜]
local notation "M" => Matrix (Fin 2) (Fin 2) 𝕜
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

theorem smooth_height : ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℝ) ∞ (height (𝕜 := 𝕜)) := by
  have h (j : Fin 2) : ContDiff ℝ ∞ (fun x : M => x 1 j) :=
    (Matrix.entryLinearMap ℝ 𝕜 (1 : Fin 2) j).toContinuousLinearMap.contDiff
  intro g
  have hn := Matrix.GeneralLinearGroup.det_ne_zero g
  have hd : ContDiffAt ℝ ∞ (fun x : M => Real.log (‖x.det‖ / (‖x 1 0‖ ^ 2 + ‖x 1 1‖ ^ 2))) g.val :=
    ((contDiff_det.contDiffAt.norm 𝕜 hn).div (((h 0).norm_sq (𝕜 := 𝕜)).add ((h 1).norm_sq (𝕜 := 𝕜))).contDiffAt
      (row_pos g).ne').log (div_ne_zero (norm_ne_zero_iff.mpr hn) (row_pos g).ne')
  exact hd.contMDiffAt.comp g (Units.contMDiff_val g)

theorem height_upper (u : upperUnipotent 2 𝕜) (g : G) : height (u.val * g) = height g := by
  have h : u.val.val 1 0 = 0 := u.property.1 (by decide : (0 : Fin 2) < 1)
  have hu : u.val.val.det = 1 := by simp
  simp [height, row, Matrix.det_mul, hu, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem height_diag (a : Fin 2 → 𝕜ˣ) (g : G) :
    height (Iwasawa.diagonalUnits a * g) = Real.log (‖(a 0 : 𝕜)‖ / ‖(a 1 : 𝕜)‖) + height g := by
  have h0 := norm_ne_zero_iff.mpr (a 0).ne_zero
  have h1 := norm_ne_zero_iff.mpr (a 1).ne_zero
  have hr : row (Iwasawa.diagonalUnits a * g) = ‖(a 1 : 𝕜)‖ ^ 2 * row g := by
    simp only [row, Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul,
      norm_mul, mul_pow, mul_add]
  rw [height, height, hr, Units.val_mul, Matrix.det_mul, Iwasawa.diagonalUnits_val,
    Matrix.det_diagonal, Fin.prod_univ_two, norm_mul, norm_mul,
    ← Real.log_mul (div_ne_zero h0 h1) (div_ne_zero
      (norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)) (row_pos g).ne')]
  congr 1
  have hr' := (row_pos g).ne'
  field_simp

/-- The normalized spherical section of real frequency `s` and multiplicity `d`. -/
def wave (d s : ℝ) (g : G) : ℂ :=
  Complex.exp ((1 / 2 - (2 * π * s : ℝ) * Complex.I) * (d * height g : ℝ))

/-- The translated pair used for the compact integral. -/
def wavePair (d s : ℝ) (h g : G) : ℂ := conj (wave d s g) * wave d s (g * h)

private theorem wavePair_exp (d s : ℝ) (h g : G) : wavePair d s h g =
    Complex.exp (conj (1 / 2 - (2 * π * s : ℝ) * Complex.I) * (d * height g : ℝ) +
      (1 / 2 - (2 * π * s : ℝ) * Complex.I) * (d * height (g * h) : ℝ)) := by
  rw [wavePair, wave, wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.exp_add]

theorem smooth_wavePair (d s : ℝ) (h : G) :
    ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (wavePair d s h) := by
  simp only [funext (wavePair_exp d s h)]
  let z : ℂ := 1 / 2 - (2 * π * s : ℝ) * Complex.I
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ × ℝ => Complex.exp
      (conj z * (d * x.1 : ℝ) + z * (d * x.2 : ℝ))) := by
    apply ContDiff.cexp
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)))
  exact h₁.contMDiff.comp (smooth_height.prodMk_space (smooth_height.comp contMDiff_mul_right))

theorem wavePair_diag_upper (d s : ℝ) (h : G) (a : Fin 2 → 𝕜ˣ) (u : upperUnipotent 2 𝕜) (g : G) :
    wavePair d s h (Iwasawa.diagonalUnits a * u.val * g) =
      Complex.exp (d * Real.log (‖(a 0 : 𝕜)‖ / ‖(a 1 : 𝕜)‖) : ℝ) * wavePair d s h g := by
  rw [wavePair_exp, wavePair_exp, ← Complex.exp_add]
  simp only [mul_assoc, height_diag, height_upper, map_sub, map_mul, map_div₀,
    map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  ring

theorem wavePair_real (s : ℝ) (h : Langlands.GeneralLinear 2 ℝ) :
    IsModulusEquivariant (wavePair 1 s h) := by
  intro x u g
  rw [matrixExpUnit_diagonal, wavePair_diag_upper]
  simp only [Units.val_mk0, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_sub, Real.log_exp,
    one_mul, Complex.ofReal_sub, Fin.sum_univ_two, modulusExponent]
  norm_num
  ring_nf
  exact Or.inl trivial

private theorem complex_character_two (a : Fin 2 → ℂˣ) :
    principalSeriesCharacter ℂ 2 (modulusCharacter 2) a =
      Complex.exp (2 * Real.log (‖(a 0 : ℂ)‖ / ‖(a 1 : ℂ)‖) : ℝ) := by
  have hn (i : Fin 2) : ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (a i).ne_zero))
  rw [modulus_mul_eq, Fin.prod_univ_two, ← Complex.cpow_add _ _ (hn 0),
    ← Complex.cpow_add _ _ (hn 1), ← Complex.ofReal_exp, two_mul, Real.exp_add,
    Real.exp_log (div_pos (norm_pos_iff.mpr (a 0).ne_zero) (norm_pos_iff.mpr (a 1).ne_zero))]
  norm_num [Complex.cpow_neg]
  ring

theorem wavePair_complex (s : ℝ) (h : Langlands.GeneralLinear 2 ℂ) :
    wavePair 2 s h ∈ principalSeries ℂ 2 (modulusCharacter 2) := by
  refine ⟨smooth_wavePair _ _ _, fun a u g => ?_⟩
  rw [wavePair_diag_upper, complex_character_two]

end Langlands.KazhdanPatterson.KPArchRadial
