import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion
import Langlands.Representation.Archimedean.RealBlockFourierFinite
import Langlands.Representation.Archimedean.RealTemperedFormProof

/-!
# Weight vectors on `GL_2(ℝ)`

The functions `w(g) = |det g|^a (det g)^q β(g)^u \overline{β(g)}^v` with `β(g) = g₂₂ - i g₂₁`,
for `a ∈ ℂ`, `q ∈ ℕ` and `u, v ∈ ℤ`. They have right weight `v - u` under rotations, their right
derivatives are explicit combinations of functions of the same family, and suitable members span
the `K`-finite functions of real principal series of `GL_2(ℝ)`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoWeightVectors

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion
open Langlands.Archimedean.RealBlockFourierFinite

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => Langlands.GeneralLinear 2 ℝ

/-- The formula `|det y|^a (det y)^q β^u β̄^v` with `β = y₂₂ - i y₂₁`, on all real matrices. -/
def weightFormula (a : ℂ) (q : ℕ) (u v : ℤ) (y : M2) : ℂ :=
  ((|y.det| : ℝ) : ℂ) ^ a * ((y.det : ℝ) : ℂ) ^ q * bottomEntry y ^ u *
    starRingEnd ℂ (bottomEntry y) ^ v

/-- The function `w(g) = |det g|^a (det g)^q β(g)^u β̄(g)^v` on `GL_2(ℝ)`. -/
def weightVector (a : ℂ) (q : ℕ) (u v : ℤ) (g : GL2) : ℂ :=
  weightFormula a q u v (g : M2)

/-! ## Smoothness -/

theorem contDiffAt_zpow_comp {f : M2 → ℂ} {y : M2} (hf : ContDiffAt ℝ ∞ f y) (hy : f y ≠ 0)
    (u : ℤ) : ContDiffAt ℝ ∞ (fun z => f z ^ u) y := by
  rcases u with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hf.pow n
  · simp only [zpow_negSucc]
    exact (hf.pow (n + 1)).inv (pow_ne_zero _ hy)

theorem contDiff_conjBottom : ContDiff ℝ ∞ (fun y : M2 => starRingEnd ℂ (bottomEntry y)) := by
  have h := Complex.conjCLE.contDiff.comp contDiff_bottomEntry
  exact h

theorem conj_bottomEntry_ne_zero {y : M2} (h : y.det ≠ 0) :
    starRingEnd ℂ (bottomEntry y) ≠ 0 :=
  (map_ne_zero (starRingEnd ℂ)).mpr (bottomEntry_ne_zero h)

theorem contDiffAt_weightFormula (a : ℂ) (q : ℕ) (u v : ℤ) {y : M2} (hy : y.det ≠ 0) :
    ContDiffAt ℝ ∞ (weightFormula a q u v) y := by
  have habs : ContDiffAt ℝ ∞ (fun z : M2 => |z.det|) y :=
    (contDiffAt_abs hy).comp y contDiff_det.contDiffAt
  have h1 := PrincipalSeriesExtension.contDiffAt_ofReal_cpow habs (abs_pos.mpr hy) a
  have h2 : ContDiffAt ℝ ∞ (fun z : M2 => ((z.det : ℝ) : ℂ) ^ q) y :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_det).pow q).contDiffAt
  have h3 := contDiffAt_zpow_comp contDiff_bottomEntry.contDiffAt (bottomEntry_ne_zero hy) u
  have h4 := contDiffAt_zpow_comp contDiff_conjBottom.contDiffAt (conj_bottomEntry_ne_zero hy) v
  exact ((h1.mul h2).mul h3).mul h4

theorem contMDiff_weightVector (a : ℂ) (q : ℕ) (u v : ℤ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (weightVector a q u v) :=
  contMDiff_of_contDiffOn (ψ := weightFormula a q u v)
    (fun _ hy => (contDiffAt_weightFormula a q u v
      ((Matrix.isUnit_iff_isUnit_det _).mp hy).ne_zero).contDiffWithinAt)
    fun _ => rfl

theorem continuous_weightVector (a : ℂ) (q : ℕ) (u v : ℤ) : Continuous (weightVector a q u v) :=
  (contMDiff_weightVector a q u v).continuous

/-- The lowest weight vector of the module `GLTwoLowestVector` belongs to the family. -/
theorem lowestVector_eq_weightVector (t : ℂ) (k : ℕ) :
    lowestVector t k = weightVector (t - k / 2) k (-(k : ℤ)) 0 := by
  funext g
  simp [lowestVector, lowestFormula, weightVector, weightFormula, zpow_neg, zpow_natCast]

/-! ## Rotations and special values -/

theorem conj_bottomEntry_mul_rot (y : M2) (θ : ℝ) :
    starRingEnd ℂ (bottomEntry (y * (blockRotation 2 0 θ : M2))) =
      Complex.exp (θ * I) * starRingEnd ℂ (bottomEntry y) := by
  rw [bottomEntry_mul_rot, map_mul, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

/-- `w` has weight `v - u` under the rotations acting on the right. -/
theorem weightVector_mul_rot (a : ℂ) (q : ℕ) (u v : ℤ) (θ : ℝ) (g : GL2) :
    weightVector a q u v (g * blockRotation 2 0 θ) =
      Complex.exp (((v - u : ℤ) : ℂ) * θ * I) * weightVector a q u v g := by
  unfold weightVector weightFormula
  rw [Units.val_mul, Matrix.det_mul, det_rot, mul_one, conj_bottomEntry_mul_rot,
    bottomEntry_mul_rot, mul_zpow, mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have e : Complex.exp (((v - u : ℤ) : ℂ) * θ * I) =
      Complex.exp ((u : ℂ) * -(θ * I)) * Complex.exp ((v : ℂ) * (θ * I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

theorem weightVector_one (a : ℂ) (q : ℕ) (u v : ℤ) : weightVector a q u v 1 = 1 := by
  simp [weightVector, weightFormula, bottomEntry]

theorem weightVector_epsUnit (a : ℂ) (q : ℕ) (u v : ℤ) :
    weightVector a q u v epsUnit = (-1) ^ q := by
  simp [weightVector, weightFormula, coe_epsUnit, bottomEntry, Matrix.det_fin_two_of]

theorem weightVector_rot (a : ℂ) (q : ℕ) (u v : ℤ) (θ : ℝ) :
    weightVector a q u v (blockRotation 2 0 θ) = Complex.exp (((v - u : ℤ) : ℂ) * θ * I) := by
  have h := weightVector_mul_rot a q u v θ 1
  rwa [one_mul, weightVector_one, mul_one] at h

theorem rot_mul_epsUnit (θ : ℝ) :
    blockRotation 2 0 θ * epsUnit = epsUnit * blockRotation 2 0 (-θ) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, rot_val, rot_val, coe_epsUnit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

theorem weightVector_rot_epsUnit (a : ℂ) (q : ℕ) (u v : ℤ) (θ : ℝ) :
    weightVector a q u v (blockRotation 2 0 θ * epsUnit) =
      (-1) ^ q * Complex.exp (((u - v : ℤ) : ℂ) * θ * I) := by
  rw [rot_mul_epsUnit, weightVector_mul_rot, weightVector_epsUnit]
  have e : (((v - u : ℤ) : ℂ) * ((-θ : ℝ) : ℂ) * I) = ((u - v : ℤ) : ℂ) * θ * I := by
    push_cast
    ring
  rw [e]
  ring

/-- The left Fourier coefficients of `w` at the identity: only the mode `v - u` survives. -/
theorem blockFourierCoefficient_weightVector_one (a : ℂ) (q : ℕ) (u v : ℤ) (n : ℤ) :
    blockFourierCoefficient 2 0 n (weightVector a q u v) 1 =
      if v - u = n then 2 * (Real.pi : ℂ) else 0 := by
  rw [blockFourierCoefficient_eq_coeff]
  have e : (fun θ => weightVector a q u v (blockRotation 2 0 θ * 1)) = expMode (v - u) := by
    funext θ
    rw [mul_one, weightVector_rot, expMode]
  rw [e, coeff_expMode]

/-- The left Fourier coefficients of `w` at `ε = diag(-1, 1)`: only the mode `u - v` survives. -/
theorem blockFourierCoefficient_weightVector_epsUnit (a : ℂ) (q : ℕ) (u v : ℤ) (n : ℤ) :
    blockFourierCoefficient 2 0 n (weightVector a q u v) epsUnit =
      (-1) ^ q * if u - v = n then 2 * (Real.pi : ℂ) else 0 := by
  rw [blockFourierCoefficient_eq_coeff]
  have e : (fun θ => weightVector a q u v (blockRotation 2 0 θ * epsUnit)) =
      ((-1 : ℂ) ^ q) • expMode (u - v) := by
    funext θ
    rw [weightVector_rot_epsUnit, Pi.smul_apply, smul_eq_mul, expMode]
  rw [e, coeff_smul, coeff_expMode]

/-! ## Finitely many left modes for nonnegative exponents -/

theorem pow_mem_trigPoly {F : ℝ → ℂ} (hF : F ∈ trigPoly 1) (n : ℕ) :
    (fun θ => F θ ^ n) ∈ trigPoly n := by
  induction n with
  | zero =>
    simpa using const_mem_trigPoly 1
  | succ n ih =>
    have h := mul_mem_trigPoly ih hF
    convert h using 1
    funext θ
    simp [pow_succ]

/-- For `u, v ≥ 0`, the function `θ ↦ w(r(θ) g)` is a trigonometric polynomial of degree at most
`u + v`. -/
theorem weightVector_rot_mul_mem_trigPoly (a : ℂ) (q u v : ℕ) (g : GL2) :
    (fun θ => weightVector a q u v (blockRotation 2 0 θ * g)) ∈ trigPoly (u + v) := by
  have hb := affine_mem_trigPoly (bottomEntry (g : M2)) (bottomEntry (g : M2)) (topEntry (g : M2))
  have hc := affine_mem_trigPoly (starRingEnd ℂ (bottomEntry (g : M2)))
    (starRingEnd ℂ (bottomEntry (g : M2))) (starRingEnd ℂ (topEntry (g : M2)))
  have h := Submodule.smul_mem _ (((|(g : M2).det| : ℝ) : ℂ) ^ a * (((g : M2).det : ℝ) : ℂ) ^ q)
    (mul_mem_trigPoly (pow_mem_trigPoly hb u) (pow_mem_trigPoly hc v))
  convert h using 1
  funext θ
  simp only [weightVector, weightFormula, Units.val_mul, Matrix.det_mul, det_rot, one_mul,
    bottomEntry_rot_mul, zpow_natCast, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, map_add, map_mul,
    Complex.conj_ofReal]
  ring

/-- For `u, v ≥ 0`, the left Fourier coefficients of `w` vanish beyond the mode `u + v`. -/
theorem blockFourierCoefficient_weightVector_eq_zero (a : ℂ) (q u v : ℕ) {n : ℤ}
    (hn : ((u + v : ℕ) : ℤ) < |n|) (g : GL2) :
    blockFourierCoefficient 2 0 n (weightVector a q u v) g = 0 := by
  rw [blockFourierCoefficient_eq_coeff]
  exact coeff_eq_zero_of_mem_trigPoly (weightVector_rot_mul_mem_trigPoly a q u v g) hn

/-! ## Right derivatives -/

theorem rightDerivative_weightVector_eq_fderiv (a : ℂ) (q : ℕ) (u v : ℤ) (X : M2) (g : GL2) :
    rightDerivative (matrixModel ℝ 2) X (weightVector a q u v) g =
      fderiv ℝ (weightFormula a q u v) (g : M2) ((g : M2) * X) := by
  rw [rightDerivative_eq_fderiv (contMDiff_weightVector a q u v) X g]
  have hev : unitsExtension (weightVector a q u v) =ᶠ[𝓝 (g : M2)] weightFormula a q u v := by
    filter_upwards [isOpen_setOf_isUnit_matrix.mem_nhds (Units.isUnit g)] with y hy
    have hy' : IsUnit y := hy
    simp [unitsExtension, hy', weightVector]
  rw [hev.fderiv_eq]

theorem hasDerivAt_weightModel (A D b b' c c' τ Δ α : ℂ) (q : ℕ) (u v : ℤ) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    HasDerivAt (fun w : ℂ => A * (1 + w * τ + w ^ 2 * Δ) ^ α * (D * (1 + w * τ + w ^ 2 * Δ)) ^ q *
        (b + w * b') ^ u * (c + w * c') ^ v)
      (((α + q) * τ + u * b' / b + v * c' / c) * (A * D ^ q * b ^ u * c ^ v)) 0 := by
  have hP : HasDerivAt (fun w : ℂ => 1 + w * τ + w ^ 2 * Δ) τ 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).mul_const τ).const_add 1).add
      (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const Δ)
    refine h.congr_deriv ?_
    simp
  have h1 := hP.cpow_const (c := α) (by simp)
  have h2 := (hP.const_mul D).pow q
  have hl : ∀ e e' : ℂ, HasDerivAt (fun w : ℂ => e + w * e') e' 0 := fun e e' => by
    have h := ((hasDerivAt_id (0 : ℂ)).mul_const e').const_add e
    simpa using h
  have h3 := (hasDerivAt_zpow u (b + 0 * b') (Or.inl (by simpa using hb))).comp (0 : ℂ) (hl b b')
  have h4 := (hasDerivAt_zpow v (c + 0 * c') (Or.inl (by simpa using hc))).comp (0 : ℂ) (hl c c')
  have h := (((h1.const_mul A).mul h2).mul h3).mul h4
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_cpow, mul_one, Function.comp_apply]
  rw [zpow_sub_one₀ hb, zpow_sub_one₀ hc]
  rcases q with _ | q
  · simp only [CharP.cast_eq_zero, zero_mul, add_zero, pow_zero, mul_one]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp

/-- The right derivative of `w` along `X`: with `β' = β(gX)`,
`R(X) w (g) = ((a + q) tr X + u β'/β + v β̄'/β̄) w(g)`. -/
theorem rightDerivative_weightVector (a : ℂ) (q : ℕ) (u v : ℤ) (X : M2) (g : GL2) :
    rightDerivative (matrixModel ℝ 2) X (weightVector a q u v) g =
      ((a + q) * (X.trace : ℂ) + u * bottomEntry ((g : M2) * X) / bottomEntry (g : M2) +
        v * starRingEnd ℂ (bottomEntry ((g : M2) * X)) / starRingEnd ℂ (bottomEntry (g : M2))) *
        weightVector a q u v g := by
  have hD := det_ne_zero g
  have hb := bottomEntry_ne_zero hD
  have hc := conj_bottomEntry_ne_zero hD
  have hd : DifferentiableAt ℝ (weightFormula a q u v) (g : M2) :=
    (contDiffAt_weightFormula a q u v hD).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => (g : M2) + s • ((g : M2) * X)) ((g : M2) * X) 0 := by
    have h := HasDerivAt.smul_const (𝕜' := ℝ) (hasDerivAt_id (0 : ℝ)) ((g : M2) * X)
    simpa using h.const_add (g : M2)
  have hline := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [← rightDerivative_weightVector_eq_fderiv] at hline
  have he := hasDerivAt_weightModel (((|(g : M2).det| : ℝ) : ℂ) ^ a)
    (((g : M2).det : ℝ) : ℂ) (bottomEntry (g : M2)) (bottomEntry ((g : M2) * X))
    (starRingEnd ℂ (bottomEntry (g : M2))) (starRingEnd ℂ (bottomEntry ((g : M2) * X)))
    ((X.trace : ℝ) : ℂ) ((X.det : ℝ) : ℂ) a q u v hb hc
  have he' := he
  rw [← Complex.ofReal_zero] at he'
  have hreal := he'.comp_ofReal
  have hp : ∀ᶠ s : ℝ in 𝓝 0, 0 < 1 + s * X.trace + s ^ 2 * X.det := by
    have hcont : Continuous (fun s : ℝ => 1 + s * X.trace + s ^ 2 * X.det) := by fun_prop
    exact (hcont.tendsto 0).eventually_const_lt (by norm_num)
  have hev : (weightFormula a q u v ∘ fun s : ℝ => (g : M2) + s • ((g : M2) * X)) =ᶠ[𝓝 0]
      fun s : ℝ => ((|(g : M2).det| : ℝ) : ℂ) ^ a *
        (1 + (s : ℂ) * ((X.trace : ℝ) : ℂ) + (s : ℂ) ^ 2 * ((X.det : ℝ) : ℂ)) ^ a *
        ((((g : M2).det : ℝ) : ℂ) *
          (1 + (s : ℂ) * ((X.trace : ℝ) : ℂ) + (s : ℂ) ^ 2 * ((X.det : ℝ) : ℂ))) ^ q *
        (bottomEntry (g : M2) + (s : ℂ) * bottomEntry ((g : M2) * X)) ^ u *
        (starRingEnd ℂ (bottomEntry (g : M2)) +
          (s : ℂ) * starRingEnd ℂ (bottomEntry ((g : M2) * X))) ^ v := by
    filter_upwards [hp] with s hs
    simp only [Function.comp_apply, weightFormula]
    rw [det_line, bottomEntry_line, abs_mul, abs_of_pos hs, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) hs.le, map_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have := (hreal.congr_of_eventuallyEq hev).unique hline
  rw [← this]
  unfold weightVector weightFormula
  ring

theorem bottomEntry_mul_e11 (y : M2) : bottomEntry (y * e11) = -(I * (y 1 0 : ℂ)) := by
  simp [bottomEntry, e11, Matrix.mul_apply, Fin.sum_univ_two]

theorem bottomEntry_mul_e12 (y : M2) : bottomEntry (y * e12) = (y 1 0 : ℂ) := by
  simp [bottomEntry, e12, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_e11 : ((e11.trace : ℝ) : ℂ) = 1 := by simp [e11, Matrix.trace_fin_two]

theorem trace_e12 : ((e12.trace : ℝ) : ℂ) = 0 := by simp [e12, Matrix.trace_fin_two]

/-- `β̄ - β = 2i y₂₁`. -/
theorem conj_bottomEntry_sub (y : M2) :
    starRingEnd ℂ (bottomEntry y) - bottomEntry y = 2 * I * (y 1 0 : ℂ) := by
  simp [bottomEntry, map_sub, map_mul, Complex.conj_ofReal]
  ring

/-- The weight vector with exponents shifted by `(du, dv)`, as a multiple of `w`. -/
theorem weightVector_shift (a : ℂ) (q : ℕ) (u v du dv : ℤ) (g : GL2) :
    weightVector a q (u + du) (v + dv) g =
      bottomEntry (g : M2) ^ du * starRingEnd ℂ (bottomEntry (g : M2)) ^ dv *
        weightVector a q u v g := by
  have hD := det_ne_zero g
  unfold weightVector weightFormula
  rw [zpow_add₀ (bottomEntry_ne_zero hD), zpow_add₀ (conj_bottomEntry_ne_zero hD)]
  ring

theorem weightVector_raise (a : ℂ) (q : ℕ) (u v : ℤ) (g : GL2) :
    weightVector a q (u - 1) (v + 1) g =
      (bottomEntry (g : M2))⁻¹ * starRingEnd ℂ (bottomEntry (g : M2)) * weightVector a q u v g := by
  have hD := det_ne_zero g
  unfold weightVector weightFormula
  rw [zpow_sub_one₀ (bottomEntry_ne_zero hD), zpow_add_one₀ (conj_bottomEntry_ne_zero hD)]
  ring

theorem weightVector_lower (a : ℂ) (q : ℕ) (u v : ℤ) (g : GL2) :
    weightVector a q (u + 1) (v - 1) g =
      bottomEntry (g : M2) * (starRingEnd ℂ (bottomEntry (g : M2)))⁻¹ * weightVector a q u v g := by
  have hD := det_ne_zero g
  unfold weightVector weightFormula
  rw [zpow_add_one₀ (bottomEntry_ne_zero hD), zpow_sub_one₀ (conj_bottomEntry_ne_zero hD)]
  ring

/-- The right derivative along `E₁₂` is tridiagonal:
`R(E₁₂) w_{u,v} = (2i)⁻¹ (u w_{u-1,v+1} + (v - u) w_{u,v} - v w_{u+1,v-1})`. -/
theorem rightDerivative_e12_weightVector (a : ℂ) (q : ℕ) (u v : ℤ) :
    rightDerivative (matrixModel ℝ 2) e12 (weightVector a q u v) =
      fun g => (2 * I)⁻¹ * ((u : ℂ) * weightVector a q (u - 1) (v + 1) g +
        ((v : ℂ) - u) * weightVector a q u v g - (v : ℂ) * weightVector a q (u + 1) (v - 1) g) := by
  funext g
  have hD := det_ne_zero g
  have hb := bottomEntry_ne_zero hD
  have hc := conj_bottomEntry_ne_zero hD
  rw [rightDerivative_weightVector, trace_e12, bottomEntry_mul_e12]
  simp only [weightVector_raise, weightVector_lower]
  have h10 : ((g : M2) 1 0 : ℂ) = (starRingEnd ℂ (bottomEntry (g : M2)) - bottomEntry (g : M2)) /
      (2 * I) := by
    rw [conj_bottomEntry_sub]
    field_simp
  rw [Complex.conj_ofReal, h10]
  field_simp
  ring

/-- The Cauchy-Riemann operator on `w`:
`2 R(E₁₁) w_{u,v} + 2i R(E₁₂) w_{u,v} = (2(a + q) + 2v) w_{u,v} - 2v w_{u+1,v-1}`. -/
theorem holo_weightVector (a : ℂ) (q : ℕ) (u v : ℤ) (g : GL2) :
    2 * rightDerivative (matrixModel ℝ 2) e11 (weightVector a q u v) g +
        2 * I * rightDerivative (matrixModel ℝ 2) e12 (weightVector a q u v) g =
      (2 * (a + q) + 2 * v) * weightVector a q u v g -
        2 * v * weightVector a q (u + 1) (v - 1) g := by
  have hD := det_ne_zero g
  have hb := bottomEntry_ne_zero hD
  have hc := conj_bottomEntry_ne_zero hD
  rw [rightDerivative_weightVector, rightDerivative_weightVector, trace_e11, trace_e12,
    bottomEntry_mul_e11, bottomEntry_mul_e12]
  simp only [weightVector_lower]
  have h10 : ((g : M2) 1 0 : ℂ) = (starRingEnd ℂ (bottomEntry (g : M2)) - bottomEntry (g : M2)) /
      (2 * I) := by
    rw [conj_bottomEntry_sub]
    field_simp
  rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, h10]
  field_simp
  ring_nf

/-- The identity matrix acts on `w` by `2(a + q) + u + v`. -/
theorem rightDerivative_one_weightVector (a : ℂ) (q : ℕ) (u v : ℤ) (g : GL2) :
    rightDerivative (matrixModel ℝ 2) 1 (weightVector a q u v) g =
      (2 * (a + q) + u + v) * weightVector a q u v g := by
  have hD := det_ne_zero g
  have hb := bottomEntry_ne_zero hD
  have hc := conj_bottomEntry_ne_zero hD
  rw [rightDerivative_weightVector, mul_one, Matrix.trace_one, Fintype.card_fin]
  field_simp
  push_cast
  ring

/-! ## Principal series -/

theorem weightVector_diag_mul (a : ℂ) (q : ℕ) (u v : ℤ) (x : Fin 2 → ℝˣ)
    (n : upperUnipotent 2 ℝ) (g : GL2) :
    weightVector a q u v (Iwasawa.diagonalUnits x * n.val * g) =
      ((|(x 0 : ℝ)| : ℝ) : ℂ) ^ a * ((x 0 : ℝ) : ℂ) ^ q *
        (((|(x 1 : ℝ)| : ℝ) : ℂ) ^ a * ((x 1 : ℝ) : ℂ) ^ q * ((x 1 : ℝ) : ℂ) ^ (u + v)) *
        weightVector a q u v g := by
  have hu10 : (n.val : M2) 1 0 = 0 := n.2.1 (by decide : (0 : Fin 2) < 1)
  have hu11 : (n.val : M2) 1 1 = 1 := n.2.2 1
  have hu00 : (n.val : M2) 0 0 = 1 := n.2.2 0
  have hdetu : (n.val : M2).det = 1 := by
    rw [Matrix.det_fin_two, hu10, hu00, hu11]
    ring
  have hdet : ((Iwasawa.diagonalUnits x * n.val * g : GL2) : M2).det =
      (x 0 : ℝ) * (x 1 : ℝ) * (g : M2).det := by
    simp only [Units.val_mul, Matrix.det_mul, hdetu, Iwasawa.diagonalUnits, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.det_diagonal, Fin.prod_univ_two]
    ring
  have hrow : ∀ j, ((Iwasawa.diagonalUnits x * n.val * g : GL2) : M2) 1 j =
      (x 1 : ℝ) * (g : M2) 1 j := by
    intro j
    simp only [Units.val_mul, Iwasawa.diagonalUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hu10, hu11]
    simp
  have hbot : bottomEntry ((Iwasawa.diagonalUnits x * n.val * g : GL2) : M2) =
      ((x 1 : ℝ) : ℂ) * bottomEntry (g : M2) := by
    simp only [bottomEntry, hrow]
    push_cast
    ring
  have hx1 : ((x 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (x 1).ne_zero
  unfold weightVector weightFormula
  rw [hdet, hbot, abs_mul_cpow, abs_mul_cpow, Complex.ofReal_mul, Complex.ofReal_mul, mul_pow,
    mul_pow, map_mul, Complex.conj_ofReal, mul_zpow, mul_zpow, zpow_add₀ hx1]
  ring

theorem sign_pow_mod_two {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    (((x / |x|) : ℝ) : ℂ) ^ (k % 2) = (((x / |x|) : ℝ) : ℂ) ^ k := by
  have hs : (((x / |x|) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hx), Complex.ofReal_one]
  conv_rhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul, hs, one_pow, mul_one]

/-- For a complex character datum `d` with `m = |weight d|` and `k = m + 1`, and `u + v = m - 1`,
the weight vector `|det|^{t - 3k/2 + 1} det^k β^u β̄^v` lies in the principal series of the
characters `cLow d = sgn^k |·|^{t - m/2}` and `cHigh d = |·|^{t + m/2}` (in this order). -/
theorem weightVector_mem_principalSeries (d : ComplexCharacterData) (u v : ℤ)
    (huv : u + v = (d.weight.natAbs : ℤ) - 1) :
    weightVector (d.exponent - 3 * ((d.weight.natAbs + 1 : ℕ) : ℂ) / 2 + 1)
        (d.weight.natAbs + 1) u v ∈
      principalSeries ℝ 2 (realPositionCharacter
        [.character (RealTemperedForm.cLow d), .character (RealTemperedForm.cHigh d)]) := by
  refine ⟨contMDiff_weightVector _ _ _ _, fun x n g => ?_⟩
  rw [weightVector_diag_mul]
  congr 1
  simp only [principalSeriesCharacter, Fin.prod_univ_two, realPositionCharacter,
    Module.finrank_self, pow_one, Real.norm_eq_abs, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, (RealTemperedForm.cLow d).character_eq, (RealTemperedForm.cHigh d).character_eq]
  simp only [RealTemperedForm.cLow, RealTemperedForm.cHigh, RealJacquetFrobenius.charData,
    Fin.val_zero, pow_zero, one_mul]
  have hx0 : (x 0 : ℝ) ≠ 0 := (x 0).ne_zero
  have hx1 : (x 1 : ℝ) ≠ 0 := (x 1).ne_zero
  have h0 : (0 : ℝ) < |(x 0 : ℝ)| := abs_pos.mpr hx0
  have h1 : (0 : ℝ) < |(x 1 : ℝ)| := abs_pos.mpr hx1
  have hn0 : ((|(x 0 : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hn1 : ((|(x 1 : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [sign_pow_mod_two hx0]
  set m := d.weight.natAbs
  set t := d.exponent
  -- the first coordinate
  have e0 : ((|(x 0 : ℝ)| : ℝ) : ℂ) ^ (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) *
      ((x 0 : ℝ) : ℂ) ^ (m + 1) =
      (((x 0 : ℝ) / |(x 0 : ℝ)| : ℝ) : ℂ) ^ (m + 1) * ((|(x 0 : ℝ)| : ℝ) : ℂ) ^ (t - m / 2) *
        ((|(x 0 : ℝ)| : ℝ) : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2 - 0) := by
    rw [abs_cpow_mul_pow hx0, mul_assoc, ← Complex.cpow_add _ _ hn0]
    congr 2
    push_cast
    ring
  -- the second coordinate: `x^{q + u + v} = x^{2m} = |x|^{2m}`
  have hpow : ((x 1 : ℝ) : ℂ) ^ (m + 1) * ((x 1 : ℝ) : ℂ) ^ (u + v) =
      ((|(x 1 : ℝ)| : ℝ) : ℂ) ^ ((2 * m : ℕ) : ℂ) := by
    rw [huv, Complex.cpow_natCast, ← zpow_natCast, ← zpow_add₀ (by exact_mod_cast hx1)]
    have : ((m + 1 : ℕ) : ℤ) + ((m : ℤ) - 1) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]
    have hs : ((|(x 1 : ℝ)| : ℝ) : ℂ) ^ 2 = (((x 1 : ℝ) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    rw [pow_mul, pow_mul, hs]
  have e1 : ((|(x 1 : ℝ)| : ℝ) : ℂ) ^ (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) *
      ((|(x 1 : ℝ)| : ℝ) : ℂ) ^ ((2 * m : ℕ) : ℂ) =
      ((|(x 1 : ℝ)| : ℝ) : ℂ) ^ (t + m / 2) *
        ((|(x 1 : ℝ)| : ℝ) : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2 - 1) := by
    rw [← Complex.cpow_add _ _ hn1, ← Complex.cpow_add _ _ hn1]
    congr 1
    push_cast
    ring
  calc _ = (((|(x 0 : ℝ)| : ℝ) : ℂ) ^ (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) *
        ((x 0 : ℝ) : ℂ) ^ (m + 1)) *
        (((|(x 1 : ℝ)| : ℝ) : ℂ) ^ (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) *
          (((x 1 : ℝ) : ℂ) ^ (m + 1) * ((x 1 : ℝ) : ℂ) ^ (u + v))) := by ring
    _ = _ := by
      rw [e0, hpow, e1]

end Langlands.NormalizedIntertwining.Archimedean.GLTwoWeightVectors
