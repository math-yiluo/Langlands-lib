import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion

/-!
# Holomorphic vectors as Fourier transforms of the lowest weight vector

Let `φ` be a smooth function of moderate growth on `GL_2(ℝ)` with right weight `k = k' + 1`,
with `R(1) φ = 2t φ`, and satisfying the Cauchy–Riemann condition
`2 R(E₁₁) φ + 2i R(E₁₂) φ = (2t + k) φ`. Then there is a polynomially bounded sequence `μ`
on `ℤ` with `φ(g) = ∑ₙ μ(n) Ê_n(g) / 2π` for every `g`, where `Ê_n(g)` is the Fourier
coefficient of weight `n` of `θ ↦ E(r(θ) g)` for `E = lowestVector t k`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator Nat
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestTransform

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
open Langlands.NormalizedIntertwining.Archimedean.GLTwoDisk
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => Langlands.GeneralLinear 2 ℝ

/-! ## Positive scalars -/

/-- The scalar matrix `e^s · 1`. -/
def posScalar (s : ℝ) : GL2 :=
  ⟨Real.exp s • (1 : M2), Real.exp (-s) • (1 : M2), by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul], by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul]⟩

theorem coe_posScalar (s : ℝ) : ((posScalar s : GL2) : M2) = Real.exp s • (1 : M2) := rfl

theorem posScalar_zero : posScalar 0 = 1 := by
  apply Units.ext
  rw [coe_posScalar, Real.exp_zero, one_smul, Units.val_one]

/-- If `R(1) f = c f` for a smooth `f`, then `f(g e^s) = e^{cs} f(g)`. -/
theorem central_ode {f : GL2 → ℂ} (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) {c : ℂ}
    (hc : ∀ g, rightDerivative (matrixModel ℝ 2) 1 f g = c * f g) (g : GL2) (s : ℝ) :
    f (g * posScalar s) = Complex.exp (c * s) * f g := by
  set curve : ℝ → M2 := fun s => Real.exp s • (g : M2) with hcurvedef
  have hcurve : ∀ s, ((g * posScalar s : GL2) : M2) = curve s := fun s => by
    rw [Units.val_mul, coe_posScalar, Matrix.mul_smul, mul_one]
  set h : ℝ → ℂ := fun s => f (g * posScalar s) with hhdef
  have hh : h = unitsExtension f ∘ curve := by
    funext s
    simp only [hhdef, Function.comp]
    rw [← hcurve, unitsExtension_val]
  have hderiv : ∀ s, HasDerivAt h (c * h s) s := by
    intro s
    have hunit : IsUnit (curve s) := by
      rw [← hcurve]
      exact Units.isUnit _
    have hcd : HasDerivAt curve (curve s) s := (Real.hasDerivAt_exp s).smul_const (g : M2)
    have h1 := (differentiableAt_unitsExtension hf hunit).hasFDerivAt.comp_hasDerivAt s hcd
    have h3 : c * h s = fderiv ℝ (unitsExtension f) (curve s) (curve s) := by
      simp only [hhdef]
      rw [← hc (g * posScalar s), rightDerivative_eq_fderiv hf, hcurve, mul_one]
    rw [h3, hh]
    exact h1
  set k : ℝ → ℂ := fun s => Complex.exp (-(c * s)) * h s with hkdef
  have hk : ∀ s, HasDerivAt k 0 s := by
    intro s
    have he : HasDerivAt (fun s : ℝ => Complex.exp (-(c * s))) (Complex.exp (-(c * s)) * -c) s := by
      have h0 : HasDerivAt (fun s : ℝ => -(c * (s : ℂ))) (-c) s := by
        have := ((hasDerivAt_id s).ofReal_comp.const_mul c).neg
        convert this using 1
        · funext x; simp
        · simp
      exact h0.cexp
    have := he.mul (hderiv s)
    convert this using 1
    ring
  have hconst : k s = k 0 :=
    is_const_of_deriv_eq_zero (fun x => (hk x).differentiableAt) (fun x => (hk x).deriv) s 0
  have hk0 : k 0 = f g := by
    simp only [hkdef, hhdef, posScalar_zero, mul_one, Complex.ofReal_zero, mul_zero, neg_zero,
      Complex.exp_zero, one_mul]
  rw [hk0] at hconst
  simp only [hkdef, hhdef] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-! ## The Iwasawa decomposition of `GL_2(ℝ)⁺` -/

theorem exists_iwasawa (g : GL2) (hg : 0 < (g : M2).det) :
    ∃ z : ℂ, 0 < z.im ∧ ∃ s θ : ℝ, g = iw z * posScalar s * blockRotation 2 0 θ := by
  set p := (g : M2) 0 0 with hp
  set q := (g : M2) 0 1 with hq
  set r := (g : M2) 1 0 with hr
  set u := (g : M2) 1 1 with hu
  have hdet : (g : M2).det = p * u - q * r := by
    rw [Matrix.det_fin_two]
  set ζ : ℂ := (u : ℂ) + (r : ℂ) * I with hζdef
  have hζ : ζ ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [hζdef] at h1 h2
    rw [hdet, h1, h2] at hg
    simp at hg
  set ρ := ‖ζ‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.mpr hζ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = u / ρ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = r / ρ := ⟨_, rfl⟩
  have hcos : Real.cos (Complex.arg ζ) = a := by
    rw [Complex.cos_arg hζ, ha]
    simp [hζdef, hρdef]
  have hsin : Real.sin (Complex.arg ζ) = b := by
    rw [Complex.sin_arg, hb]
    simp [hζdef, hρdef]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [← hcos, ← hsin]
    linear_combination Real.cos_sq_add_sin_sq (Complex.arg ζ)
  have hua : u = ρ * a := by rw [ha]; field_simp
  have hrb : r = ρ * b := by rw [hb]; field_simp
  have hy : 0 < (p * a - q * b) / ρ := by
    apply div_pos _ hρ
    have h1 : p * u - q * r = ρ * (p * a - q * b) := by rw [hua, hrb]; ring
    rw [hdet, h1] at hg
    exact pos_of_mul_pos_right hg hρ.le
  refine ⟨⟨-(p * b + q * a) / ρ, (p * a - q * b) / ρ⟩, hy, Real.log ρ, Complex.arg ζ, ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_iw (ne_of_gt hy), iwMat_eq, coe_posScalar,
    Real.exp_log hρ, rot_val, hcos, hsin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hp, ← hq, ← hr, ← hu]
  · field_simp
    linear_combination (-p) * hab
  · field_simp
    linear_combination (-q) * hab
  · exact hrb
  · exact hua

/-! ## Invariance of the expansion -/

theorem blockFourierCoefficient_mul_rot {f : GL2 → ℂ} {κ : ℂ}
    (hf : ∀ g θ, f (g * blockRotation 2 0 θ) = Complex.exp (κ * θ * I) * f g)
    (n : ℤ) (g : GL2) (θ : ℝ) :
    blockFourierCoefficient 2 0 n f (g * blockRotation 2 0 θ) =
      Complex.exp (κ * θ * I) * blockFourierCoefficient 2 0 n f g := by
  unfold blockFourierCoefficient
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ'
  rw [← mul_assoc, hf]
  ring

theorem blockFourierCoefficient_mul_posScalar {f : GL2 → ℂ} {c : ℂ}
    (hf : ∀ g s, f (g * posScalar s) = Complex.exp (c * s) * f g)
    (n : ℤ) (g : GL2) (s : ℝ) :
    blockFourierCoefficient 2 0 n f (g * posScalar s) =
      Complex.exp (c * s) * blockFourierCoefficient 2 0 n f g := by
  unfold blockFourierCoefficient
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ'
  rw [← mul_assoc, hf]
  ring

/-! ## The coefficient sequence -/

/-- The weights `k + 2j` of the positive side. -/
def posMode (k' : ℕ) (j : ℕ) : ℤ := ((k' + 1 + 2 * j : ℕ) : ℤ)

/-- The weights `-(k + 2j)` of the negative side. -/
def negMode (k' : ℕ) (j : ℕ) : ℤ := -((k' + 1 + 2 * j : ℕ) : ℤ)

theorem posMode_injective (k' : ℕ) : Function.Injective (posMode k') := by
  intro i j h
  simp only [posMode] at h
  omega

theorem negMode_injective (k' : ℕ) : Function.Injective (negMode k') := by
  intro i j h
  simp only [negMode] at h
  omega

/-- The sequence on `ℤ` with values `ν⁺ j` at `k + 2j`, `ν⁻ j` at `-(k + 2j)` and `0`
elsewhere. -/
def modeSeq (k' : ℕ) (νp νn : ℕ → ℂ) (n : ℤ) : ℂ :=
  Function.extend (posMode k') νp 0 n + Function.extend (negMode k') νn 0 n

theorem modeSeq_posMode (k' : ℕ) (νp νn : ℕ → ℂ) (j : ℕ) :
    modeSeq k' νp νn (posMode k' j) = νp j := by
  rw [modeSeq, (posMode_injective k').extend_apply, Function.extend_apply', Pi.zero_apply,
    add_zero]
  rintro ⟨i, hi⟩
  simp only [posMode, negMode] at hi
  omega

theorem modeSeq_negMode (k' : ℕ) (νp νn : ℕ → ℂ) (j : ℕ) :
    modeSeq k' νp νn (negMode k' j) = νn j := by
  rw [modeSeq, (negMode_injective k').extend_apply, Function.extend_apply', Pi.zero_apply,
    zero_add]
  rintro ⟨i, hi⟩
  simp only [posMode, negMode] at hi
  omega

theorem modeSeq_eq_zero (k' : ℕ) (νp νn : ℕ → ℂ) (n : ℤ) (hp : n ∉ Set.range (posMode k'))
    (hn : n ∉ Set.range (negMode k')) : modeSeq k' νp νn n = 0 := by
  rw [modeSeq, Function.extend_apply' _ _ _ hp, Function.extend_apply' _ _ _ hn, Pi.zero_apply,
    add_zero]

theorem norm_extend_le {f : ℕ → ℤ} (hinj : Function.Injective f)
    (hf : ∀ j : ℕ, (j : ℝ) ≤ |((f j : ℤ) : ℝ)|) {ν : ℕ → ℂ} {K : ℝ}
    {q : ℕ} (hK : 0 ≤ K) (hν : ∀ j, ‖ν j‖ ≤ K * (1 + j) ^ q) (n : ℤ) :
    ‖Function.extend f ν 0 n‖ ≤ K * (1 + |(n : ℝ)|) ^ q := by
  by_cases h : ∃ j, f j = n
  · obtain ⟨j, rfl⟩ := h
    rw [hinj.extend_apply]
    calc ‖ν j‖ ≤ K * (1 + j) ^ q := hν j
      _ ≤ K * (1 + |((f j : ℤ) : ℝ)|) ^ q := by
        gcongr
        exact hf j
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero]
    exact mul_nonneg hK (by positivity)

theorem abs_posMode (k' j : ℕ) : (j : ℝ) ≤ |((posMode k' j : ℤ) : ℝ)| := by
  rw [posMode, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (by omega : j ≤ k' + 1 + 2 * j)

theorem abs_negMode (k' j : ℕ) : (j : ℝ) ≤ |((negMode k' j : ℤ) : ℝ)| := by
  rw [negMode, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (by omega : j ≤ k' + 1 + 2 * j)

/-! ## Elementary algebra -/

theorem choose_mul_ne_zero (k' j : ℕ) : (((j + k').choose k' : ℂ) * (-1) ^ j) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k' j)).ne')
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem norm_div_choose_le (k' j : ℕ) (a : ℂ) :
    ‖a / (((j + k').choose k' : ℂ) * (-1) ^ j)‖ ≤ ‖a‖ := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
  apply div_le_self (norm_nonneg _)
  exact_mod_cast Nat.choose_pos (Nat.le_add_left k' j)

theorem coeff_alg {x c s P Y v : ℂ} (hb : c * s ≠ 0) (hP : P ≠ 0) :
    x / (c * s) * (P * (Y * (c * (s * v)))) / P = Y * (x * v) := by
  calc _ = Y * (x * v) * ((c * s) / (c * s)) * (P / P) := by ring
    _ = _ := by rw [div_self hb, div_self hP, mul_one, mul_one]

theorem value_alg {ψv A Y W : ℂ} (h1 : A * Y = 1) (hW : W ≠ 0) :
    ψv = A * W * (Y * ψv * W⁻¹) := by
  linear_combination (-ψv) * h1 + (-(ψv * A * Y)) * (mul_inv_cancel₀ hW)

theorem sign_alg {a A W c v : ℂ} (ha : a * a = 1) :
    a * A * W * (a * c * v) = A * W * (c * v) := by
  linear_combination (A * W * c * v) * ha

theorem cast_two_pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by norm_cast

theorem two_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-! ## Transport of the expansion along `A K` -/

theorem hasSum_mul_rot {t : ℂ} {k : ℕ} {μ : ℤ → ℂ} {ψ : GL2 → ℂ}
    (hrot : ∀ g θ, ψ (g * blockRotation 2 0 θ) = Complex.exp ((k : ℂ) * θ * I) * ψ g)
    {g : GL2} (h : HasSum (fun n => μ n * blockFourierCoefficient 2 0 n (lowestVector t k) g /
      (2 * Real.pi)) (ψ g)) (θ : ℝ) :
    HasSum (fun n => μ n * blockFourierCoefficient 2 0 n (lowestVector t k)
      (g * blockRotation 2 0 θ) / (2 * Real.pi)) (ψ (g * blockRotation 2 0 θ)) := by
  rw [hrot]
  convert h.mul_left (Complex.exp ((k : ℂ) * θ * I)) using 1
  funext n
  rw [blockFourierCoefficient_mul_rot (fun g θ => lowestVector_mul_rot t k θ g) n g θ]
  ring

theorem hasSum_mul_posScalar {t : ℂ} {k : ℕ} {μ : ℤ → ℂ} {ψ : GL2 → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ)
    (hcent : ∀ g, rightDerivative (matrixModel ℝ 2) 1 ψ g = 2 * t * ψ g)
    {g : GL2} (h : HasSum (fun n => μ n * blockFourierCoefficient 2 0 n (lowestVector t k) g /
      (2 * Real.pi)) (ψ g)) (s : ℝ) :
    HasSum (fun n => μ n * blockFourierCoefficient 2 0 n (lowestVector t k)
      (g * posScalar s) / (2 * Real.pi)) (ψ (g * posScalar s)) := by
  rw [central_ode hψ hcent]
  convert h.mul_left (Complex.exp (2 * t * s)) using 1
  funext n
  rw [blockFourierCoefficient_mul_posScalar
    (central_ode (contMDiff_lowestVector t k) (rightDerivative_one_lowestVector t k)) n g s]
  ring

/-! ## The main theorem -/

/-- A smooth function of moderate growth on `GL_2(ℝ)` with right weight `k' + 1`, central
eigenvalue `2t` and satisfying the Cauchy–Riemann condition is the sum
`∑ₙ μ(n) Ê_n / 2π` of the Fourier coefficients of the lowest weight vector `E`, for a
polynomially bounded `μ`. -/
theorem exists_lowestTransform (t : ℂ) (k' : ℕ) {ψ : GL2 → ℂ} {C : ℝ} {N : ℕ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ)
    (hholo : IsHoloEigen (2 * t + ((k' + 1 : ℕ) : ℂ)) ψ)
    (hcent : ∀ g, rightDerivative (matrixModel ℝ 2) 1 ψ g = 2 * t * ψ g)
    (hrot : ∀ g θ, ψ (g * blockRotation 2 0 θ) =
      Complex.exp (((k' + 1 : ℕ) : ℂ) * θ * I) * ψ g)
    (hg : ∀ g, ‖ψ g‖ ≤ C * unitHeight (A := M2) g ^ N) :
    ∃ (μ : ℤ → ℂ) (K : ℝ) (q : ℕ), (∀ n : ℤ, ‖μ n‖ ≤ K * (1 + |(n : ℝ)|) ^ q) ∧
      ∀ g, HasSum (fun n => μ n * blockFourierCoefficient 2 0 n (lowestVector t (k' + 1)) g /
        (2 * Real.pi)) (ψ g) := by
  -- the reflected function `x ↦ ψ(ε x)`
  obtain ⟨ψ', hψ'def⟩ : ∃ f : GL2 → ℂ, f = fun x => ψ (epsUnit * x) := ⟨_, rfl⟩
  have hψ' : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ' := by
    rw [hψ'def]
    exact hψ.comp contMDiff_mul_left
  have hRψ' : ∀ X g, rightDerivative (matrixModel ℝ 2) X ψ' g =
      rightDerivative (matrixModel ℝ 2) X ψ (epsUnit * g) := by
    intro X g
    have e : (fun h => ψ (epsUnit * g * h)) = fun h => ψ (epsUnit * (g * h)) :=
      funext fun h => by rw [mul_assoc]
    rw [hψ'def]
    simp only [rightDerivative]
    rw [e]
    rfl
  have hholo' : IsHoloEigen (2 * t + ((k' + 1 : ℕ) : ℂ)) ψ' := by
    intro g
    rw [hRψ', hRψ', hψ'def]
    exact hholo (epsUnit * g)
  have hC := nonneg_of_growth hg
  have hg' : ∀ g, ‖ψ' g‖ ≤ (C * unitHeight (A := M2) epsUnit ^ N) * unitHeight (A := M2) g ^ N := by
    intro g
    rw [hψ'def]
    calc ‖ψ (epsUnit * g)‖ ≤ C * unitHeight (A := M2) (epsUnit * g) ^ N := hg _
      _ ≤ C * (unitHeight (A := M2) epsUnit * unitHeight (A := M2) g) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_unitHeight _))
          (unitHeight_mul_le _ _) N) hC
      _ = _ := by rw [mul_pow, ← mul_assoc]
  obtain ⟨cp, Kp, qp, hcp, hsp⟩ := exists_diskCoefficients (k' + 1) hψ hholo hg
  obtain ⟨cn, Kn, qn, hcn, hsn⟩ := exists_diskCoefficients (k' + 1) hψ' hholo' hg'
  obtain ⟨νp, hνp⟩ : ∃ ν : ℕ → ℂ, ∀ j, ν j = cp j / (((j + k').choose k' : ℂ) * (-1) ^ j) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨νn, hνn⟩ : ∃ ν : ℕ → ℂ,
      ∀ j, ν j = (-1) ^ (k' + 1) * cn j / (((j + k').choose k' : ℂ) * (-1) ^ j) :=
    ⟨_, fun _ => rfl⟩
  have hsq : ((-1 : ℂ) ^ (k' + 1)) * (-1) ^ (k' + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hy_cancel : ∀ z : ℂ, 0 < z.im → (z.im : ℂ) ^ (t + ((k' + 1 : ℕ) : ℂ) / 2) *
      (z.im : ℂ) ^ (-(2 * t + ((k' + 1 : ℕ) : ℂ)) / 2) = 1 := by
    intro z hz
    have hy : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    rw [← Complex.cpow_add _ _ hy]
    have e : t + ((k' + 1 : ℕ) : ℂ) / 2 + -(2 * t + ((k' + 1 : ℕ) : ℂ)) / 2 = 0 := by ring
    rw [e, Complex.cpow_zero]
  -- the expansion at `iw z`
  have hpos : ∀ z : ℂ, 0 < z.im → HasSum (fun n => modeSeq k' νp νn n *
      blockFourierCoefficient 2 0 n (lowestVector t (k' + 1)) (iw z) / (2 * Real.pi))
      (ψ (iw z)) := by
    intro z hz
    have hdet : 0 < ((iw z : GL2) : M2).det := by rw [det_iw hz.ne']; exact hz
    have hw1 : (1 + cayleyInv z) ^ (k' + 1) ≠ 0 :=
      pow_ne_zero _ (one_add_ne_zero (norm_cayleyInv_lt hz))
    refine ((posMode_injective k').hasSum_iff ?_).mp ?_
    · intro n hn
      by_cases hlt : n < ((k' + 1 : ℕ) : ℤ)
      · rw [blockFourierCoefficient_lowestVector_of_det_pos t (k' + 1) n hlt _ hdet, mul_zero,
          zero_div]
      · have hneg : n ∉ Set.range (negMode k') := by
          rintro ⟨j, rfl⟩
          simp only [negMode] at hlt
          omega
        rw [modeSeq_eq_zero k' νp νn n hn hneg, zero_mul, zero_div]
    · convert (hsp z hz).mul_left ((z.im : ℂ) ^ (t + ((k' + 1 : ℕ) : ℂ) / 2) *
        (1 + cayleyInv z) ^ (k' + 1)) using 1
      · funext j
        have hE : blockFourierCoefficient 2 0 (posMode k' j) (lowestVector t (k' + 1)) (iw z) =
            _ := blockFourierCoefficient_lowestVector_iw t k' j hz
        simp only [Function.comp_apply]
        rw [modeSeq_posMode, hE, hνp, neg_pow (cayleyInv z) j, cast_two_pi]
        exact coeff_alg (choose_mul_ne_zero k' j) two_pi_ne_zero
      · rw [holoCoord]
        exact value_alg (hy_cancel z hz) hw1
  -- the expansion at `ε iw z`
  have hneg : ∀ z : ℂ, 0 < z.im → HasSum (fun n => modeSeq k' νp νn n *
      blockFourierCoefficient 2 0 n (lowestVector t (k' + 1)) (epsUnit * iw z) / (2 * Real.pi))
      (ψ (epsUnit * iw z)) := by
    intro z hz
    have hdet : ((epsUnit * iw z : GL2) : M2).det < 0 := by
      rw [det_epsUnit_mul, det_iw hz.ne']
      linarith
    have hw1 : (1 + cayleyInv z) ^ (k' + 1) ≠ 0 :=
      pow_ne_zero _ (one_add_ne_zero (norm_cayleyInv_lt hz))
    refine ((negMode_injective k').hasSum_iff ?_).mp ?_
    · intro n hn
      by_cases hlt : -((k' + 1 : ℕ) : ℤ) < n
      · rw [blockFourierCoefficient_lowestVector_of_det_neg t (k' + 1) n hlt _ hdet, mul_zero,
          zero_div]
      · have hp : n ∉ Set.range (posMode k') := by
          rintro ⟨j, rfl⟩
          simp only [posMode] at hlt
          omega
        rw [modeSeq_eq_zero k' νp νn n hp hn, zero_mul, zero_div]
    · convert (hsn z hz).mul_left ((z.im : ℂ) ^ (t + ((k' + 1 : ℕ) : ℂ) / 2) *
        (1 + cayleyInv z) ^ (k' + 1)) using 1
      · funext j
        have hE : blockFourierCoefficient 2 0 (negMode k' j) (lowestVector t (k' + 1))
            (epsUnit * iw z) = _ := blockFourierCoefficient_lowestVector_eps_iw t k' j hz
        simp only [Function.comp_apply]
        rw [modeSeq_negMode, hE, hνn, neg_pow (cayleyInv z) j, cast_two_pi,
          coeff_alg (choose_mul_ne_zero k' j) two_pi_ne_zero]
        exact sign_alg hsq
      · rw [holoCoord, hψ'def]
        exact value_alg (hy_cancel z hz) hw1
  refine ⟨modeSeq k' νp νn, max Kp 0 + max Kn 0, max qp qn, ?_, ?_⟩
  · intro n
    have hpow : ∀ j : ℕ, (1 + (j : ℝ)) ^ qp ≤ (1 + (j : ℝ)) ^ (max qp qn) ∧
        (1 + (j : ℝ)) ^ qn ≤ (1 + (j : ℝ)) ^ (max qp qn) := fun j =>
      ⟨pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg j)) (le_max_left _ _),
        pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg j)) (le_max_right _ _)⟩
    have hbp : ∀ j, ‖νp j‖ ≤ max Kp 0 * (1 + j) ^ (max qp qn) := by
      intro j
      rw [hνp]
      calc _ ≤ ‖cp j‖ := norm_div_choose_le k' j _
        _ ≤ Kp * (1 + j) ^ qp := hcp j
        _ ≤ max Kp 0 * (1 + j) ^ qp :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow j).1 (le_max_right _ _)
    have hbn : ∀ j, ‖νn j‖ ≤ max Kn 0 * (1 + j) ^ (max qp qn) := by
      intro j
      rw [hνn]
      calc _ ≤ ‖(-1) ^ (k' + 1) * cn j‖ := norm_div_choose_le k' j _
        _ = ‖cn j‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ Kn * (1 + j) ^ qn := hcn j
        _ ≤ max Kn 0 * (1 + j) ^ qn :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow j).2 (le_max_right _ _)
    calc ‖modeSeq k' νp νn n‖
        ≤ ‖Function.extend (posMode k') νp 0 n‖ + ‖Function.extend (negMode k') νn 0 n‖ := by
          rw [modeSeq]
          exact norm_add_le _ _
      _ ≤ max Kp 0 * (1 + |(n : ℝ)|) ^ max qp qn + max Kn 0 * (1 + |(n : ℝ)|) ^ max qp qn :=
          add_le_add (norm_extend_le (posMode_injective k') (abs_posMode k') (le_max_right _ _)
            hbp n) (norm_extend_le (negMode_injective k') (abs_negMode k') (le_max_right _ _)
            hbn n)
      _ = _ := by ring
  · intro g
    rcases lt_or_gt_of_ne (det_ne_zero g) with hd | hd
    · have hd' : 0 < ((epsUnit * g : GL2) : M2).det := by
        rw [det_epsUnit_mul]
        linarith
      obtain ⟨z, hz, s, θ, he⟩ := exists_iwasawa _ hd'
      have hgeq : g = epsUnit * iw z * posScalar s * blockRotation 2 0 θ := by
        calc g = epsUnit * (epsUnit * g) := by rw [← mul_assoc, epsUnit_mul_self, one_mul]
          _ = _ := by rw [he]; simp only [mul_assoc]
      rw [hgeq]
      exact hasSum_mul_rot hrot (hasSum_mul_posScalar hψ hcent (hneg z hz) s) θ
    · obtain ⟨z, hz, s, θ, he⟩ := exists_iwasawa g hd
      rw [he]
      exact hasSum_mul_rot hrot (hasSum_mul_posScalar hψ hcent (hpos z hz) s) θ

end Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestTransform
