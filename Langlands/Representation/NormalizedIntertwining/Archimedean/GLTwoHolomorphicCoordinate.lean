import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Holomorphic coordinates on `GL_2(ℝ)`

For `z = x + iy` with `y ≠ 0` let `iw z` be the matrix `[[y, -x], [0, 1]]` of `GL_2(ℝ)`.
For a smooth function `ψ` on `GL_2(ℝ)` the coordinate function `z ↦ ψ(iw z)` has real
derivative `v ↦ y⁻¹ (Im v · R(E₁₁) ψ - Re v · R(E₁₂) ψ)(iw z)`. If
`2 R(E₁₁) ψ + 2i R(E₁₂) ψ = μ ψ` on the upper half plane, then `z ↦ y^{-μ/2} ψ(iw z)` is
holomorphic there. If moreover all iterated right derivatives `R(E₁₂)^n ψ` vanish at `1`,
then `ψ` vanishes at every `iw z` with `y > 0`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic

open Langlands.GeneralLinear Langlands.Archimedean

/-- The diagonal matrix unit `E₁₁` (indices `0, 0`). -/
def e11 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The matrix unit `E₁₂` (indices `0, 1`). -/
def e12 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The matrix `[[Im z, -Re z], [0, 1]]`. -/
def iwMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  z.im • e11 - z.re • e12 + !![0, 0; 0, 1]

theorem iwMat_eq (z : ℂ) : iwMat z = !![z.im, -z.re; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [iwMat, e11, e12]

/-- The inverse of `iwMat z` for `Im z ≠ 0`. -/
def iwInvMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.im⁻¹, z.re * z.im⁻¹; 0, 1]

theorem iwMat_mul_iwInvMat {z : ℂ} (hz : z.im ≠ 0) : iwMat z * iwInvMat z = 1 := by
  rw [iwMat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwInvMat, Matrix.mul_apply, Fin.sum_univ_two, hz]
  field_simp
  ring

theorem iwInvMat_mul_iwMat {z : ℂ} (hz : z.im ≠ 0) : iwInvMat z * iwMat z = 1 := by
  rw [iwMat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwInvMat, Matrix.mul_apply, Fin.sum_univ_two, hz]
  ring

open Classical in
/-- The element `n(-x) a(y) = [[y, -x], [0, 1]]` of `GL_2(ℝ)` for `z = x + iy` with `y ≠ 0`,
and `1` when `y = 0`. -/
def iw (z : ℂ) : Langlands.GeneralLinear 2 ℝ :=
  if hz : z.im ≠ 0 then ⟨iwMat z, iwInvMat z, iwMat_mul_iwInvMat hz, iwInvMat_mul_iwMat hz⟩
  else 1

theorem coe_iw {z : ℂ} (hz : z.im ≠ 0) :
    ((iw z : Langlands.GeneralLinear 2 ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = iwMat z := by
  simp [iw, hz]

theorem iw_I : iw Complex.I = 1 := by
  apply Units.ext
  rw [coe_iw (by simp), iwMat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The real-linear part of `iwMat`. -/
def iwLin : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Complex.imCLM.smulRight e11 - Complex.reCLM.smulRight e12

theorem hasFDerivAt_iwMat (z : ℂ) : HasFDerivAt iwMat iwLin z := by
  have h1 : HasFDerivAt (fun w : ℂ => w.im • e11) (Complex.imCLM.smulRight e11) z :=
    (Complex.imCLM.smulRight e11).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => w.re • e12) (Complex.reCLM.smulRight e12) z :=
    (Complex.reCLM.smulRight e12).hasFDerivAt
  exact (h1.sub h2).add_const _

/-- `iwLin v = iwMat z · X_v` with `X_v = y⁻¹ (Im v E₁₁ - Re v E₁₂)`. -/
theorem iwLin_eq_mul {z : ℂ} (hz : z.im ≠ 0) (v : ℂ) :
    iwLin v = iwMat z * ((v.im / z.im) • e11 - (v.re / z.im) • e12) := by
  rw [iwMat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iwLin, e11, e12, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

theorem rightDerivative_sub_smul (f : Langlands.GeneralLinear 2 ℝ → ℂ) (a b : ℝ)
    (X Y : Matrix (Fin 2) (Fin 2) ℝ) (g : Langlands.GeneralLinear 2 ℝ) :
    rightDerivative (matrixModel ℝ 2) (a • X - b • Y) f g =
      (a : ℂ) * rightDerivative (matrixModel ℝ 2) X f g -
        (b : ℂ) * rightDerivative (matrixModel ℝ 2) Y f g := by
  unfold rightDerivative
  rw [map_sub, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- The derivative of the coordinate function `z ↦ ψ(iw z)`. -/
def coordDeriv (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.imCLM.smulRight
      ((z.im : ℂ)⁻¹ * rightDerivative (matrixModel ℝ 2) e11 ψ (iw z)) -
    Complex.reCLM.smulRight ((z.im : ℂ)⁻¹ * rightDerivative (matrixModel ℝ 2) e12 ψ (iw z))

theorem hasFDerivAt_coord {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) {z : ℂ} (hz : z.im ≠ 0) :
    HasFDerivAt (fun w => ψ (iw w)) (coordDeriv ψ z) z := by
  have hunit : IsUnit (iwMat z) := by
    rw [← coe_iw hz]
    exact Units.isUnit _
  have hD := (differentiableAt_unitsExtension hψ hunit).hasFDerivAt.comp z (hasFDerivAt_iwMat z)
  have hev : (fun w => ψ (iw w)) =ᶠ[𝓝 z] (unitsExtension ψ ∘ iwMat) := by
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} :=
      isOpen_ne_fun Complex.continuous_im continuous_const
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [Function.comp_apply]
    rw [← coe_iw hw, unitsExtension_val]
  refine (hD.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  · simp only [ContinuousLinearMap.comp_apply, coordDeriv, _root_.sub_apply,
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.reCLM_apply]
    rw [iwLin_eq_mul hz v, ← coe_iw hz, ← rightDerivative_eq_fderiv hψ,
      rightDerivative_sub_smul]
    simp only [Complex.real_smul, Complex.ofReal_div]
    ring

theorem coordDeriv_one (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (z : ℂ) :
    coordDeriv ψ z 1 = -((z.im : ℂ)⁻¹ * rightDerivative (matrixModel ℝ 2) e12 ψ (iw z)) := by
  simp [coordDeriv]

theorem coordDeriv_I (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (z : ℂ) :
    coordDeriv ψ z Complex.I = (z.im : ℂ)⁻¹ * rightDerivative (matrixModel ℝ 2) e11 ψ (iw z) := by
  simp [coordDeriv]

/-- The weighted coordinate function `z ↦ (Im z)^{-μ/2} ψ(iw z)`. -/
def holoCoord (μ : ℂ) (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (z : ℂ) : ℂ :=
  (z.im : ℂ) ^ (-μ / 2) * ψ (iw z)

/-- The Cauchy-Riemann condition `2 R(E₁₁) ψ + 2i R(E₁₂) ψ = μ ψ` on all of `GL_2(ℝ)`. -/
def IsHoloEigen (μ : ℂ) (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) : Prop :=
  ∀ g, 2 * rightDerivative (matrixModel ℝ 2) e11 ψ g +
      2 * Complex.I * rightDerivative (matrixModel ℝ 2) e12 ψ g = μ * ψ g

theorem hasDerivAt_holoCoord {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (h : IsHoloEigen μ ψ) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (holoCoord μ ψ)
      (-holoCoord (μ + 2) (rightDerivative (matrixModel ℝ 2) e12 ψ) z) z := by
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hslit : ((z.im : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hz
  have h1 : HasFDerivAt (fun w : ℂ => ((w.im : ℝ) : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM) z :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
  have h2 := ((Complex.hasStrictDerivAt_cpow_const (c := -μ / 2)
    hslit).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z h1
  have h3 := h2.mul (hasFDerivAt_coord hψ hz.ne')
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ h3 ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hpow : (z.im : ℂ) ^ (-(μ + 2) / 2) = (z.im : ℂ) ^ (-μ / 2) * (z.im : ℂ)⁻¹ := by
    rw [show -(μ + 2) / 2 = -μ / 2 - 1 by ring, Complex.cpow_sub _ _ hy, Complex.cpow_one,
      div_eq_mul_inv]
  have hpow' : (z.im : ℂ) ^ (-μ / 2 - 1) = (z.im : ℂ) ^ (-μ / 2) * (z.im : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hy, Complex.cpow_one, div_eq_mul_inv]
  have hv := h (iw z)
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Complex.imCLM_apply, coordDeriv, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.real_smul, holoCoord, hpow,
    hpow', Function.comp_apply]
  conv_lhs => rw [← Complex.re_add_im v]
  linear_combination
    (-((z.im : ℂ) ^ (-μ / 2) * (z.im : ℂ)⁻¹ * (v.im : ℂ) / 2)) * hv

theorem contMDiff_const_smul {f : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hf : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f) (c : ℂ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (c • f) :=
  ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

theorem e11_mul_e12_sub : e11 * e12 - e12 * e11 = e12 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e11, e12]

/-- If `ψ` satisfies the Cauchy-Riemann condition with `μ`, then `R(E₁₂) ψ` satisfies it with
`μ + 2`. -/
theorem isHoloEigen_rightDerivative {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (h : IsHoloEigen μ ψ) :
    IsHoloEigen (μ + 2) (rightDerivative (matrixModel ℝ 2) e12 ψ) := by
  set A := rightDerivative (matrixModel ℝ 2) e11 ψ
  set B := rightDerivative (matrixModel ℝ 2) e12 ψ
  have hA : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ A := contMDiff_rightDerivative hψ e11
  have hB : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ B := contMDiff_rightDerivative hψ e12
  have hfun : (2 : ℂ) • A + (2 * Complex.I) • B = μ • ψ := by
    funext g
    simpa [mul_assoc] using h g
  have hR := congrArg (rightDerivative (matrixModel ℝ 2) e12) hfun
  rw [rightDerivative_add (contMDiff_const_smul hA _) (contMDiff_const_smul hB _),
    rightDerivative_smul hA, rightDerivative_smul hB, rightDerivative_smul hψ] at hR
  have hC := congrFun (rightDerivative_commutator hψ e11 e12) 
  rw [e11_mul_e12_sub] at hC
  intro g
  have hRg := congrFun hR g
  have hCg := hC g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hRg hCg
  linear_combination hRg + 2 * hCg

/-- The iterates `R(E₁₂)ⁿ ψ`. -/
def iterE12 (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (n : ℕ) : Langlands.GeneralLinear 2 ℝ → ℂ :=
  (rightDerivative (matrixModel ℝ 2) e12)^[n] ψ

theorem iterE12_succ (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) (n : ℕ) :
    iterE12 ψ (n + 1) = rightDerivative (matrixModel ℝ 2) e12 (iterE12 ψ n) :=
  Function.iterate_succ_apply' _ _ _

theorem iterE12_spec {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (h : IsHoloEigen μ ψ) (n : ℕ) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (iterE12 ψ n) ∧
      IsHoloEigen (μ + 2 * n) (iterE12 ψ n) := by
  induction n with
  | zero => simpa [iterE12] using ⟨hψ, h⟩
  | succ n ih =>
    rw [iterE12_succ]
    refine ⟨contMDiff_rightDerivative ih.1 e12, ?_⟩
    have := isHoloEigen_rightDerivative ih.1 ih.2
    rwa [show μ + 2 * n + 2 = μ + 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring] at this

/-- The upper half plane. -/
def upperHalf : Set ℂ := {z | 0 < z.im}

theorem isOpen_upperHalf : IsOpen upperHalf :=
  isOpen_lt continuous_const Complex.continuous_im

theorem iteratedDeriv_holoCoord {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (h : IsHoloEigen μ ψ) (n : ℕ) :
    ∀ z ∈ upperHalf, iteratedDeriv n (holoCoord μ ψ) z =
      (-1) ^ n * holoCoord (μ + 2 * n) (iterE12 ψ n) z := by
  induction n with
  | zero => intro z _; simp [iterE12]
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (holoCoord μ ψ) =ᶠ[𝓝 z]
        fun w => (-1) ^ n * holoCoord (μ + 2 * n) (iterE12 ψ n) w :=
      Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hz) ih
    rw [hev.deriv_eq]
    have hspec := iterE12_spec hψ h n
    have hd := (hasDerivAt_holoCoord hspec.1 hspec.2 hz).const_mul ((-1 : ℂ) ^ n)
    rw [hd.deriv, ← iterE12_succ,
      show μ + 2 * n + 2 = μ + 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    ring

theorem differentiableOn_holoCoord {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (h : IsHoloEigen μ ψ) :
    DifferentiableOn ℂ (holoCoord μ ψ) upperHalf := fun _ hz =>
  (hasDerivAt_holoCoord hψ h hz).differentiableAt.differentiableWithinAt

theorem holoCoord_I (μ : ℂ) (ψ : Langlands.GeneralLinear 2 ℝ → ℂ) :
    holoCoord μ ψ Complex.I = ψ 1 := by
  simp [holoCoord, iw_I]

/-- **Vanishing on the Borel orbit.** If `ψ` satisfies the Cauchy-Riemann condition and all
`R(E₁₂)ⁿ ψ` vanish at `1`, then `ψ(iw z) = 0` for every `z` with `Im z > 0`. -/
theorem eq_zero_of_iterE12_one {μ : ℂ} {ψ : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hψ : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ ψ) (h : IsHoloEigen μ ψ)
    (h0 : ∀ n, iterE12 ψ n 1 = 0) {z : ℂ} (hz : 0 < z.im) : ψ (iw z) = 0 := by
  have hdiff := differentiableOn_holoCoord hψ h
  have hball : Metric.ball Complex.I 1 ⊆ upperHalf := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have := Complex.abs_im_le_norm (w - Complex.I)
    simp only [Complex.sub_im, Complex.I_im] at this
    show 0 < w.im
    have := abs_lt.1 (lt_of_le_of_lt this hw)
    linarith [this.1]
  have hloc : holoCoord μ ψ =ᶠ[𝓝 Complex.I] 0 := by
    filter_upwards [Metric.ball_mem_nhds Complex.I one_pos] with w hw
    have hs := Complex.hasSum_taylorSeries_on_ball (hdiff.mono hball) hw
    have hzero : ∀ n : ℕ, iteratedDeriv n (holoCoord μ ψ) Complex.I = 0 := by
      intro n
      rw [iteratedDeriv_holoCoord hψ h n _ (by simp [upperHalf]), holoCoord_I, h0, mul_zero]
    simp only [hzero, smul_zero] at hs
    exact hs.unique hasSum_zero
  have hU : IsPreconnected upperHalf :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hEq := (hdiff.analyticOnNhd isOpen_upperHalf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hU (by simp [upperHalf]) hloc hz
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hpow : (z.im : ℂ) ^ (-μ / 2) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hy)
  simpa [holoCoord, hpow] using hEq

end Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
