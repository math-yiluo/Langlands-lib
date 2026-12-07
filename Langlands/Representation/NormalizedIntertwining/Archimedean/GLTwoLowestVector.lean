import Langlands.Representation.NormalizedIntertwining.Archimedean.CircleDistribution
import Langlands.Representation.Archimedean.PrincipalSeriesExtension
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Mathlib.Analysis.Complex.CauchyIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoHolomorphicCoordinate

/-!
# The lowest weight vector of a discrete series in the real principal series of `GL_2(ℝ)`

For `t ∈ ℂ` and `k ∈ ℕ`, `lowestVector t k` is the function
`E(g) = |det g|^{t - k/2} (det g)^k (g₂₂ - i g₂₁)^{-k}` on `GL_2(ℝ)`. For the real induction
block `d` with `|d.weight| = k - 1` and `d.exponent = t`, it lies in the principal series of the
position characters of `[induced d]`, it has weight `k` under the rotations acting on the right,
and the identity matrix acts on it by `2t`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.CircleDistribution

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-- `g₂₂ - i g₂₁` for a real `2 × 2` matrix `g`. -/
def bottomEntry (y : M2) : ℂ := (y 1 1 : ℂ) - Complex.I * (y 1 0 : ℂ)

theorem bottomEntry_ne_zero {y : M2} (h : y.det ≠ 0) : bottomEntry y ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [bottomEntry] at hre him
  apply h
  rw [Matrix.det_fin_two, hre, him]
  ring

theorem det_ne_zero (g : Langlands.GeneralLinear 2 ℝ) : (g : M2).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit g)).ne_zero

/-- The formula `|det y|^{t - k/2} (det y)^k (y₂₂ - i y₂₁)^{-k}` on all real matrices. -/
def lowestFormula (t : ℂ) (k : ℕ) (y : M2) : ℂ :=
  ((|y.det| : ℝ) : ℂ) ^ (t - k / 2) * ((y.det : ℝ) : ℂ) ^ k * (bottomEntry y ^ k)⁻¹

/-- The function `E(g) = |det g|^{t - k/2} (det g)^k (g₂₂ - i g₂₁)^{-k}` on `GL_2(ℝ)`. -/
def lowestVector (t : ℂ) (k : ℕ) (g : Langlands.GeneralLinear 2 ℝ) : ℂ :=
  lowestFormula t k (g : M2)

theorem contDiff_entry (p q : Fin 2) : ContDiff ℝ ∞ (fun z : M2 => z p q) := by
  let L : M2 →ₗ[ℝ] ℝ :=
    { toFun := fun z => z p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

theorem contDiff_det : ContDiff ℝ ∞ (fun z : M2 => z.det) := by
  simp only [Matrix.det_fin_two]
  exact ((contDiff_entry 0 0).mul (contDiff_entry 1 1)).sub
    ((contDiff_entry 0 1).mul (contDiff_entry 1 0))

theorem contDiff_bottomEntry : ContDiff ℝ ∞ bottomEntry := by
  have h1 := Complex.ofRealCLM.contDiff.comp (contDiff_entry 1 1)
  have h0 := Complex.ofRealCLM.contDiff.comp (contDiff_entry 1 0)
  exact h1.sub (contDiff_const.mul h0)

theorem contDiffAt_lowestFormula (t : ℂ) (k : ℕ) {y : M2} (hy : y.det ≠ 0) :
    ContDiffAt ℝ ∞ (lowestFormula t k) y := by
  have habs : ContDiffAt ℝ ∞ (fun z : M2 => |z.det|) y :=
    (contDiffAt_abs hy).comp y contDiff_det.contDiffAt
  have h1 := PrincipalSeriesExtension.contDiffAt_ofReal_cpow habs (abs_pos.mpr hy)
    (t - (k : ℂ) / 2)
  have h2 : ContDiffAt ℝ ∞ (fun z : M2 => ((z.det : ℝ) : ℂ) ^ k) y :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_det).pow k).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun z : M2 => (bottomEntry z ^ k)⁻¹) y :=
    (contDiff_bottomEntry.pow k).contDiffAt.inv (pow_ne_zero _ (bottomEntry_ne_zero hy))
  exact (h1.mul h2).mul h3

theorem contMDiff_lowestVector (t : ℂ) (k : ℕ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (lowestVector t k) :=
  contMDiff_of_contDiffOn (ψ := lowestFormula t k)
    (fun _ hy => (contDiffAt_lowestFormula t k
      ((Matrix.isUnit_iff_isUnit_det _).mp hy).ne_zero).contDiffWithinAt)
    fun _ => rfl

/-! ## Principal series -/

theorem abs_cpow_mul_pow {x : ℝ} (hx : x ≠ 0) (s : ℂ) (k : ℕ) :
    ((|x| : ℝ) : ℂ) ^ s * ((x : ℝ) : ℂ) ^ k =
      (((x / |x|) : ℝ) : ℂ) ^ k * ((|x| : ℝ) : ℂ) ^ (s + k) := by
  have hpos : (0 : ℝ) < |x| := abs_pos.mpr hx
  have hne : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Complex.cpow_add _ _ hne, Complex.cpow_natCast]
  have e : ((x : ℝ) : ℂ) = (((x / |x|) : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e, mul_pow]
  ring

theorem abs_mul_cpow {x y : ℝ} (s : ℂ) :
    ((|x * y| : ℝ) : ℂ) ^ s = ((|x| : ℝ) : ℂ) ^ s * ((|y| : ℝ) : ℂ) ^ s := by
  rw [abs_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem lowestFormula_diag_mul (t : ℂ) (k : ℕ) (a : Fin 2 → ℝˣ) (u : upperUnipotent 2 ℝ)
    (g : Langlands.GeneralLinear 2 ℝ) :
    lowestVector t k (Iwasawa.diagonalUnits a * u.val * g) =
      ((((a 0 : ℝ) / |(a 0 : ℝ)|) : ℝ) : ℂ) ^ k * ((|(a 0 : ℝ)| : ℝ) : ℂ) ^ (t + k / 2) *
        ((|(a 1 : ℝ)| : ℝ) : ℂ) ^ (t - k / 2) * lowestVector t k g := by
  have hu10 : (u.val : M2) 1 0 = 0 := u.2.1 (by decide : (0 : Fin 2) < 1)
  have hu11 : (u.val : M2) 1 1 = 1 := u.2.2 1
  have hu00 : (u.val : M2) 0 0 = 1 := u.2.2 0
  have hdetu : (u.val : M2).det = 1 := by
    rw [Matrix.det_fin_two, hu10, hu00, hu11]
    ring
  have hdet : ((Iwasawa.diagonalUnits a * u.val * g : Langlands.GeneralLinear 2 ℝ) : M2).det =
      (a 0 : ℝ) * (a 1 : ℝ) * (g : M2).det := by
    simp only [Units.val_mul, Matrix.det_mul, hdetu, Iwasawa.diagonalUnits, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.det_diagonal, Fin.prod_univ_two]
    ring
  have hrow : ∀ j, ((Iwasawa.diagonalUnits a * u.val * g : Langlands.GeneralLinear 2 ℝ) : M2) 1 j =
      (a 1 : ℝ) * (g : M2) 1 j := by
    intro j
    simp only [Units.val_mul, Iwasawa.diagonalUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hu10, hu11]
    simp
  have hbot : bottomEntry ((Iwasawa.diagonalUnits a * u.val * g : Langlands.GeneralLinear 2 ℝ) :
      M2) = ((a 1 : ℝ) : ℂ) * bottomEntry (g : M2) := by
    simp only [bottomEntry, hrow]
    push_cast
    ring
  have ha0 : (a 0 : ℝ) ≠ 0 := (a 0).ne_zero
  have ha1 : (a 1 : ℝ) ≠ 0 := (a 1).ne_zero
  unfold lowestVector lowestFormula
  rw [hdet, hbot, abs_mul_cpow, abs_mul_cpow, Complex.ofReal_mul, Complex.ofReal_mul, mul_pow,
    mul_pow, mul_pow, mul_inv]
  have hk1 : (((a 1 : ℝ) : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha1)
  have e0 := abs_cpow_mul_pow ha0 (t - (k : ℂ) / 2) k
  have e2 : t - (k : ℂ) / 2 + k = t + k / 2 := by ring
  rw [e2] at e0
  linear_combination
    (((|(a 1 : ℝ)| : ℝ) : ℂ) ^ (t - k / 2) * ((|(g : M2).det| : ℝ) : ℂ) ^ (t - k / 2) *
      (((g : M2).det : ℝ) : ℂ) ^ k * (bottomEntry (g : M2) ^ k)⁻¹) * e0 +
    (((|(a 0 : ℝ)| : ℝ) : ℂ) ^ (t - k / 2) * (((a 0 : ℝ) : ℂ)) ^ k *
      ((|(a 1 : ℝ)| : ℝ) : ℂ) ^ (t - k / 2) * ((|(g : M2).det| : ℝ) : ℂ) ^ (t - k / 2) *
      (((g : M2).det : ℝ) : ℂ) ^ k * (bottomEntry (g : M2) ^ k)⁻¹) * mul_inv_cancel₀ hk1

theorem lowestVector_mem_principalSeries (d : ComplexCharacterData) (k : ℕ)
    (hk : k = d.weight.natAbs + 1) :
    lowestVector d.exponent k ∈
      principalSeries ℝ 2 (realPositionCharacter [RealBlock.induced d]) := by
  refine ⟨contMDiff_lowestVector _ _, fun a u g => ?_⟩
  rw [lowestFormula_diag_mul]
  congr 1
  simp only [principalSeriesCharacter, Fin.prod_univ_two, realPositionCharacter,
    realInducedFirstCharacter, realInducedSecondCharacter, Module.finrank_self, pow_one,
    Real.norm_eq_abs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  have h0 : (0 : ℝ) < |(a 0 : ℝ)| := abs_pos.mpr (a 0).ne_zero
  have h1 : (0 : ℝ) < |(a 1 : ℝ)| := abs_pos.mpr (a 1).ne_zero
  have hn0 : ((|(a 0 : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hn1 : ((|(a 1 : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  subst hk
  have e0 : ((|(a 0 : ℝ)| : ℝ) : ℂ) ^ (d.exponent + ((d.weight.natAbs + 1 : ℕ) : ℂ) / 2) =
      ((|(a 0 : ℝ)| : ℝ) : ℂ) ^ (d.exponent + (d.weight.natAbs : ℂ) / 2) *
        ((|(a 0 : ℝ)| : ℝ) : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2 - 0) := by
    rw [← Complex.cpow_add _ _ hn0]
    congr 1
    push_cast
    ring
  have e1 : ((|(a 1 : ℝ)| : ℝ) : ℂ) ^ (d.exponent - ((d.weight.natAbs + 1 : ℕ) : ℂ) / 2) =
      ((|(a 1 : ℝ)| : ℝ) : ℂ) ^ (d.exponent - (d.weight.natAbs : ℂ) / 2) *
        ((|(a 1 : ℝ)| : ℝ) : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2 - 1) := by
    rw [← Complex.cpow_add _ _ hn1]
    congr 1
    push_cast
    ring
  rw [e0, e1]
  ring

/-! ## Rotations -/

/-- `g₁₂ - i g₁₁` for a real `2 × 2` matrix `g`. -/
def topEntry (y : M2) : ℂ := (y 0 1 : ℂ) - Complex.I * (y 0 0 : ℂ)

open RealBlockRotation in
theorem rot_val (θ : ℝ) :
    (blockRotation 2 0 θ : M2) = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  ext i j
  rw [blockRotation_apply (by decide : 0 + 1 < 2)]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]

theorem det_rot (θ : ℝ) : (blockRotation 2 0 θ : M2).det = 1 := by
  rw [rot_val, Matrix.det_fin_two_of]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem exp_mul_I_real (θ : ℝ) :
    Complex.exp (θ * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem exp_neg_mul_I_real (θ : ℝ) :
    Complex.exp (-(θ * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  rw [← neg_mul, ← Complex.ofReal_neg, exp_mul_I_real, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem bottomEntry_mul_rot (y : M2) (θ : ℝ) :
    bottomEntry (y * (blockRotation 2 0 θ : M2)) = Complex.exp (-(θ * I)) * bottomEntry y := by
  rw [rot_val, exp_neg_mul_I_real]
  simp only [bottomEntry, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  linear_combination (-((y 1 0 : ℂ) * Complex.sin θ)) * Complex.I_sq

/-- `E` has weight `k` under the rotations acting on the right. -/
theorem lowestVector_mul_rot (t : ℂ) (k : ℕ) (θ : ℝ) (g : Langlands.GeneralLinear 2 ℝ) :
    lowestVector t k (g * blockRotation 2 0 θ) =
      Complex.exp (k * θ * I) * lowestVector t k g := by
  unfold lowestVector lowestFormula
  have e : (Complex.exp (-(θ * I)) ^ k)⁻¹ = Complex.exp (k * θ * I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    ring_nf
  rw [Units.val_mul, Matrix.det_mul, det_rot, mul_one, bottomEntry_mul_rot, mul_pow, mul_inv, e]
  ring

theorem bottomEntry_rot_mul (y : M2) (θ : ℝ) :
    bottomEntry ((blockRotation 2 0 θ : M2) * y) =
      (Real.cos θ : ℂ) * bottomEntry y + (Real.sin θ : ℂ) * topEntry y := by
  rw [rot_val]
  simp only [bottomEntry, topEntry, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  ring

theorem cos_mul_add_sin_mul (u v : ℂ) (θ : ℝ) :
    (Real.cos θ : ℂ) * u + (Real.sin θ : ℂ) * v =
      ((u - I * v) * Complex.exp (θ * I) ^ 2 + (u + I * v)) / (2 * Complex.exp (θ * I)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)), exp_mul_I_real]
  have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination (u + I * v) * h +
    (2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * v - u * (Real.sin θ : ℂ) ^ 2 +
      (Real.sin θ : ℂ) ^ 2 * v * I) * Complex.I_sq

theorem cos_mul_add_sin_mul' (u v : ℂ) (θ : ℝ) :
    (Real.cos θ : ℂ) * u + (Real.sin θ : ℂ) * v =
      ((u + I * v) * Complex.exp (-(θ * I)) ^ 2 + (u - I * v)) /
        (2 * Complex.exp (-(θ * I))) := by
  have h := cos_mul_add_sin_mul u (-v) (-θ)
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg,
    sub_neg_eq_add] at h
  rw [h]
  ring

/-- The scalar `|det g|^{t - k/2} (det g)^k`. -/
def detFactor (t : ℂ) (k : ℕ) (y : M2) : ℂ :=
  ((|y.det| : ℝ) : ℂ) ^ (t - k / 2) * ((y.det : ℝ) : ℂ) ^ k

theorem lowestVector_rot_mul (t : ℂ) (k : ℕ) (θ : ℝ) (g : Langlands.GeneralLinear 2 ℝ) :
    lowestVector t k (blockRotation 2 0 θ * g) =
      detFactor t k (g : M2) * ((2 * Complex.exp (θ * I)) ^ k /
        ((bottomEntry (g : M2) - I * topEntry (g : M2)) * Complex.exp (θ * I) ^ 2 +
          (bottomEntry (g : M2) + I * topEntry (g : M2))) ^ k) := by
  unfold lowestVector lowestFormula detFactor
  rw [Units.val_mul, Matrix.det_mul, det_rot, one_mul, bottomEntry_rot_mul, cos_mul_add_sin_mul,
    div_pow, inv_div]

theorem lowestVector_rot_mul' (t : ℂ) (k : ℕ) (θ : ℝ) (g : Langlands.GeneralLinear 2 ℝ) :
    lowestVector t k (blockRotation 2 0 θ * g) =
      detFactor t k (g : M2) * ((2 * Complex.exp (-(θ * I))) ^ k /
        ((bottomEntry (g : M2) + I * topEntry (g : M2)) * Complex.exp (-(θ * I)) ^ 2 +
          (bottomEntry (g : M2) - I * topEntry (g : M2))) ^ k) := by
  unfold lowestVector lowestFormula detFactor
  rw [Units.val_mul, Matrix.det_mul, det_rot, one_mul, bottomEntry_rot_mul, cos_mul_add_sin_mul',
    div_pow, inv_div]

theorem normSq_sub_normSq (y : M2) :
    Complex.normSq (bottomEntry y + I * topEntry y) -
      Complex.normSq (bottomEntry y - I * topEntry y) = 4 * y.det := by
  simp [Complex.normSq_apply, bottomEntry, topEntry, Matrix.det_fin_two]
  ring

/-! ## Vanishing Fourier coefficients along the left rotations -/

theorem integral_pow_div_eq_zero {a b : ℂ} (hab : ‖a‖ < ‖b‖) (k j : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (θ * I) ^ (j + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ k = 0 := by
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → a * z ^ 2 + b ≠ 0 := by
    intro z hz h
    have h1 : ‖a * z ^ 2‖ < ‖b‖ := by
      rw [norm_mul, norm_pow]
      calc ‖a‖ * ‖z‖ ^ 2 ≤ ‖a‖ * 1 := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) hz
        _ < ‖b‖ := by rwa [mul_one]
    rw [add_eq_zero_iff_eq_neg.mp h, norm_neg] at h1
    exact lt_irrefl _ h1
  have hc : (∮ z in C(0, 1), z ^ j / (a * z ^ 2 + b) ^ k) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      Set.countable_empty
    · intro z hz
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact pow_ne_zero _ (hne z (by simpa using hz))
    · intro z hz
      apply DifferentiableAt.div (by fun_prop) (by fun_prop)
      exact pow_ne_zero _ (hne z (by simpa using (Metric.mem_ball.mp hz.1).le))
  rw [circleIntegral] at hc
  simp only [deriv_circleMap, circleMap, Complex.ofReal_one, one_mul, zero_add,
    smul_eq_mul] at hc
  have e : ∀ θ : ℝ, Complex.exp (θ * I) * I *
      (Complex.exp (θ * I) ^ j / (a * Complex.exp (θ * I) ^ 2 + b) ^ k) =
      I * (Complex.exp (θ * I) ^ (j + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ k) := fun θ => by
    ring
  simp only [e, intervalIntegral.integral_const_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left I_ne_zero

theorem integral_pow_div_neg_eq_zero {a b : ℂ} (hab : ‖a‖ < ‖b‖) (k j : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(θ * I)) ^ (j + 1) / (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ k = 0 := by
  set G : ℝ → ℂ := fun θ =>
    Complex.exp (θ * I) ^ (j + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ k with hGdef
  have hG : Function.Periodic G (2 * Real.pi) := by
    intro θ
    have h := Complex.exp_mul_I_periodic (θ : ℂ)
    simp only at h
    simp only [G]
    push_cast
    rw [h]
  have h1 : (∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(θ * I)) ^ (j + 1) / (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ k) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, G (-θ) := by
    congr 1
    ext θ
    simp [G, Complex.ofReal_neg, neg_mul]
  rw [h1, intervalIntegral.integral_comp_neg, neg_zero]
  have h2 := hG.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_add_cancel, zero_add] at h2
  rw [h2]
  exact integral_pow_div_eq_zero hab k j

theorem integral_coeff_eq_zero {a b : ℂ} (hab : ‖a‖ < ‖b‖) (k : ℕ) (n : ℤ) (hn : n < k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      (2 * Complex.exp (θ * I)) ^ k / (a * Complex.exp (θ * I) ^ 2 + b) ^ k *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) + 1 = k - n := ⟨(k - n - 1).toNat, by omega⟩
  have hj' : (j : ℂ) + 1 = (k : ℂ) - (n : ℂ) := by exact_mod_cast hj
  have hw : ∀ θ : ℝ, (2 * Complex.exp (θ * I)) ^ k / (a * Complex.exp (θ * I) ^ 2 + b) ^ k *
      Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
      2 ^ k * (Complex.exp (θ * I) ^ (j + 1) / (a * Complex.exp (θ * I) ^ 2 + b) ^ k) := by
    intro θ
    have e : Complex.exp (θ * I) ^ k * Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (θ * I) ^ (j + 1) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (-(θ : ℂ) * I) * hj'
    rw [mul_pow, ← e]
    ring
  simp only [hw, intervalIntegral.integral_const_mul, integral_pow_div_eq_zero hab, mul_zero]

theorem integral_coeff_neg_eq_zero {a b : ℂ} (hab : ‖a‖ < ‖b‖) (k : ℕ) (n : ℤ) (hn : -(k : ℤ) < n) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      (2 * Complex.exp (-(θ * I))) ^ k / (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ k *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) + 1 = k + n := ⟨(k + n - 1).toNat, by omega⟩
  have hj' : (j : ℂ) + 1 = (k : ℂ) + (n : ℂ) := by exact_mod_cast hj
  have hw : ∀ θ : ℝ, (2 * Complex.exp (-(θ * I))) ^ k /
      (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ k * Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
      2 ^ k * (Complex.exp (-(θ * I)) ^ (j + 1) / (a * Complex.exp (-(θ * I)) ^ 2 + b) ^ k) := by
    intro θ
    have e : Complex.exp (-(θ * I)) ^ k * Complex.exp (-((n : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (-(θ * I)) ^ (j + 1) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination ((θ : ℂ) * I) * hj'
    rw [mul_pow, ← e]
    ring
  simp only [hw, intervalIntegral.integral_const_mul, integral_pow_div_neg_eq_zero hab, mul_zero]

/-- The Fourier coefficients of `θ ↦ E(r(θ) g)` of weight `|n| < k` vanish. -/
theorem blockFourierCoefficient_lowestVector (t : ℂ) (k : ℕ) (n : ℤ) (hn : |n| < k)
    (g : Langlands.GeneralLinear 2 ℝ) :
    blockFourierCoefficient 2 0 n (lowestVector t k) g = 0 := by
  obtain ⟨hn1, hn2⟩ := abs_lt.mp hn
  have hd := normSq_sub_normSq (g : M2)
  unfold blockFourierCoefficient
  rcases lt_or_gt_of_ne (det_ne_zero g) with hneg | hpos
  · have hlt : ‖bottomEntry (g : M2) + I * topEntry (g : M2)‖ <
        ‖bottomEntry (g : M2) - I * topEntry (g : M2)‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      linarith
    simp only [lowestVector_rot_mul', mul_assoc (detFactor _ _ _),
      intervalIntegral.integral_const_mul]
    rw [integral_coeff_neg_eq_zero hlt k n hn1, mul_zero]
  · have hlt : ‖bottomEntry (g : M2) - I * topEntry (g : M2)‖ <
        ‖bottomEntry (g : M2) + I * topEntry (g : M2)‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      linarith
    simp only [lowestVector_rot_mul, mul_assoc (detFactor _ _ _),
      intervalIntegral.integral_const_mul]
    rw [integral_coeff_eq_zero hlt k n hn2, mul_zero]

/-- For the real induction block `d` with `|d.weight| = k - 1` and `d.exponent = t`, `E` lies in
the standard module of `[induced d]`. -/
theorem lowestVector_mem_realStandardModule (d : ComplexCharacterData) (k : ℕ)
    (hk : k = d.weight.natAbs + 1) :
    lowestVector d.exponent k ∈ realStandardModule 2 [RealBlock.induced d] := by
  refine ⟨lowestVector_mem_principalSeries d k hk, fun p d' hp n hn g => ?_⟩
  rcases p with _ | _ | p <;> simp [realInducedBlockAt] at hp
  subst hp
  apply blockFourierCoefficient_lowestVector
  subst hk
  push_cast at hn ⊢
  linarith

/-! ## Right derivatives -/

theorem rightDerivative_lowestVector_eq_fderiv (t : ℂ) (k : ℕ) (X : M2)
    (g : Langlands.GeneralLinear 2 ℝ) :
    rightDerivative (matrixModel ℝ 2) X (lowestVector t k) g =
      fderiv ℝ (lowestFormula t k) (g : M2) ((g : M2) * X) := by
  rw [rightDerivative_eq_fderiv (contMDiff_lowestVector t k) X g]
  have hev : unitsExtension (lowestVector t k) =ᶠ[𝓝 (g : M2)] lowestFormula t k := by
    filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds (Units.isUnit g)] with y hy
    have hy' : IsUnit y := hy
    simp [unitsExtension, hy', lowestVector]
  rw [hev.fderiv_eq]

theorem det_line (y X : M2) (s : ℝ) :
    (y + s • (y * X)).det = y.det * (1 + s * X.trace + s ^ 2 * X.det) := by
  have hy : y + s • (y * X) = y * (1 + s • X) := by
    rw [mul_add, mul_one, Matrix.mul_smul]
  rw [hy, Matrix.det_mul]
  congr 1
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

theorem bottomEntry_line (y X : M2) (s : ℝ) :
    bottomEntry (y + s • (y * X)) = bottomEntry y + s * bottomEntry (y * X) := by
  simp only [bottomEntry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem hasDerivAt_lowestModel (A D b b' τ Δ c : ℂ) (k : ℕ) (hb : b ≠ 0) :
    HasDerivAt (fun w : ℂ => A * (1 + w * τ + w ^ 2 * Δ) ^ c * (D * (1 + w * τ + w ^ 2 * Δ)) ^ k *
        ((b + w * b') ^ k)⁻¹)
      (((c + k) * τ - k * b' / b) * (A * D ^ k * (b ^ k)⁻¹)) 0 := by
  have hP : HasDerivAt (fun w : ℂ => 1 + w * τ + w ^ 2 * Δ) τ 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).mul_const τ).const_add 1).add
      (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const Δ)
    refine h.congr_deriv ?_
    simp
  have h1 := hP.cpow_const (c := c) (by simp)
  have h2 := (hP.const_mul D).pow k
  have h3 := ((((hasDerivAt_id (0 : ℂ)).mul_const b').const_add b).pow k).inv
    (by simp [hb])
  have h := ((h1.const_mul A).mul h2).mul h3
  refine h.congr_deriv ?_
  rcases k with _ | m
  · simp
    ring
  · simp
    field_simp
    ring

/-- The right derivative of `E` along `X`:
`R(X) E (g) = ((t + k/2) tr X - k (gX)_b / g_b) E(g)` where `y_b = y₂₂ - i y₂₁`. -/
theorem rightDerivative_lowestVector (t : ℂ) (k : ℕ) (X : M2) (g : Langlands.GeneralLinear 2 ℝ) :
    rightDerivative (matrixModel ℝ 2) X (lowestVector t k) g =
      ((t + k / 2) * (X.trace : ℂ) - k * bottomEntry ((g : M2) * X) / bottomEntry (g : M2)) *
        lowestVector t k g := by
  have hD := det_ne_zero g
  have hb := bottomEntry_ne_zero hD
  have hd : DifferentiableAt ℝ (lowestFormula t k) (g : M2) :=
    (contDiffAt_lowestFormula t k hD).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => (g : M2) + s • ((g : M2) * X)) ((g : M2) * X) 0 := by
    have h := HasDerivAt.smul_const (𝕜' := ℝ) (hasDerivAt_id (0 : ℝ)) ((g : M2) * X)
    simpa using h.const_add (g : M2)
  have hline := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [← rightDerivative_lowestVector_eq_fderiv] at hline
  have he := hasDerivAt_lowestModel (((|(g : M2).det| : ℝ) : ℂ) ^ (t - k / 2))
    (((g : M2).det : ℝ) : ℂ) (bottomEntry (g : M2)) (bottomEntry ((g : M2) * X))
    ((X.trace : ℝ) : ℂ) ((X.det : ℝ) : ℂ) (t - k / 2) k hb
  have he' := he
  rw [← Complex.ofReal_zero] at he'
  have hreal := he'.comp_ofReal
  have hp : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1 + s * X.trace + s ^ 2 * X.det := by
    have hc : Continuous (fun s : ℝ => 1 + s * X.trace + s ^ 2 * X.det) := by fun_prop
    exact (hc.tendsto 0).eventually_const_lt (by norm_num)
  have hev : (lowestFormula t k ∘ fun s : ℝ => (g : M2) + s • ((g : M2) * X)) =ᶠ[𝓝 0]
      fun s : ℝ => ((|(g : M2).det| : ℝ) : ℂ) ^ (t - k / 2) *
        (1 + (s : ℂ) * ((X.trace : ℝ) : ℂ) + (s : ℂ) ^ 2 * ((X.det : ℝ) : ℂ)) ^ (t - k / 2) *
        ((((g : M2).det : ℝ) : ℂ) *
          (1 + (s : ℂ) * ((X.trace : ℝ) : ℂ) + (s : ℂ) ^ 2 * ((X.det : ℝ) : ℂ))) ^ k *
        ((bottomEntry (g : M2) + (s : ℂ) * bottomEntry ((g : M2) * X)) ^ k)⁻¹ := by
    filter_upwards [hp] with s hs
    simp only [Function.comp_apply, lowestFormula]
    rw [det_line, bottomEntry_line, abs_mul, abs_of_pos hs, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) hs.le]
    push_cast
    ring
  have := (hreal.congr_of_eventuallyEq hev).unique hline
  rw [← this]
  unfold lowestVector lowestFormula
  ring

open GLTwoHolomorphic in
/-- `E` satisfies the Cauchy-Riemann condition `2 R(E₁₁) E + 2i R(E₁₂) E = (2t + k) E`. -/
theorem isHoloEigen_lowestVector (t : ℂ) (k : ℕ) :
    IsHoloEigen (2 * t + k) (lowestVector t k) := by
  intro g
  have hb := bottomEntry_ne_zero (det_ne_zero g)
  rw [rightDerivative_lowestVector, rightDerivative_lowestVector]
  have h11 : bottomEntry ((g : M2) * e11) = -(I * ((g : M2) 1 0 : ℂ)) := by
    simp [bottomEntry, e11, Matrix.mul_apply, Fin.sum_univ_two]
  have h12 : bottomEntry ((g : M2) * e12) = ((g : M2) 1 0 : ℂ) := by
    simp [bottomEntry, e12, Matrix.mul_apply, Fin.sum_univ_two]
  have t11 : (e11.trace : ℂ) = 1 := by simp [e11, Matrix.trace_fin_two]
  have t12 : (e12.trace : ℂ) = 0 := by simp [e12, Matrix.trace_fin_two]
  rw [h11, h12, t11, t12]
  field_simp
  ring

/-- The identity matrix acts on `E` by `2t`. -/
theorem rightDerivative_one_lowestVector (t : ℂ) (k : ℕ) (g : Langlands.GeneralLinear 2 ℝ) :
    rightDerivative (matrixModel ℝ 2) 1 (lowestVector t k) g = 2 * t * lowestVector t k g := by
  have hb := bottomEntry_ne_zero (det_ne_zero g)
  rw [rightDerivative_lowestVector, mul_one, Matrix.trace_one, Fintype.card_fin]
  field_simp
  push_cast
  ring

end Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
