import Langlands.Global.HermitianHyperbolicChart
import Langlands.Global.SpecialUnitaryMarsComparison
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Real dilation on a hyperbolic Hermitian fiber -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Filter Topology
open Langlands.Global.WeilSiegel

namespace Langlands.Shimura.AlgebraInvolution

variable {B E W : Type*} [Ring B] [Algebra ℝ B] [MeasurableSpace Bˣ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (σ : AlgebraInvolution ℝ B) (q : E → B) (j : W →ₗ[ℝ] B)
  (dx : Measure E) (dw : Measure W) (dy : Measure Bˣ)

/-- The iterated integral in the chart with an invertible hyperbolic coordinate.
`j` gives the skew parameter in the algebra. -/
def hyperbolicChartIntegral (i : B) (φ : E → Bˣ → B → ℂ) : ℂ :=
  ∫ x, ∫ w, ∫ y, φ x y (σ.hyperbolicLast q i x y (j w)) ∂dy ∂dw ∂dx

variable [BorelSpace E] [FiniteDimensional ℝ E] [dx.IsAddHaarMeasure]
  [BorelSpace W] [FiniteDimensional ℝ W] [dw.IsAddHaarMeasure]
  [MeasurableMul Bˣ] [dy.IsMulLeftInvariant]

private theorem integral_units_smul (t : ℝˣ) (f : Bˣ → ℂ) :
    ∫ y, f (t • y) ∂dy = ∫ y, f y ∂dy := by
  have h (y : Bˣ) : t • y = Units.map (algebraMap ℝ B).toMonoidHom t * y := by
    apply Units.ext
    exact Algebra.smul_def (t : ℝ) (y : B)
  simp_rw [h]
  exact integral_mul_left_eq_self _ _

/-- Dilation of the test function transports the integral to the level
`t² • i`, with the two Jacobians coming from the linear and skew variables. -/
theorem hyperbolicChartIntegral_dilate (t : ℝˣ) (ht : 0 < (t : ℝ))
    (hq : ∀ x, q ((t : ℝ) • x) = (t : ℝ) ^ 2 • q x) (i : B) (φ : E → Bˣ → B → ℂ) :
    σ.hyperbolicChartIntegral q j dx dw dy i
        (fun x y z => φ ((t : ℝ) • x) (t • y) ((t : ℝ) • z)) =
      ((t : ℝ) ^ finrank ℝ E)⁻¹ • (((t : ℝ) ^ 2) ^ finrank ℝ W)⁻¹ •
        σ.hyperbolicChartIntegral q j dx dw dy ((t : ℝ) ^ 2 • i) φ := by
  let F : E → W → Bˣ → ℂ := fun x w y =>
    φ x y (σ.hyperbolicLast q ((t : ℝ) ^ 2 • i) x y (j w))
  have he (x : E) (w : W) (y : Bˣ) :
      φ ((t : ℝ) • x) (t • y) ((t : ℝ) • σ.hyperbolicLast q i x y (j w)) =
        F ((t : ℝ) • x) ((t : ℝ) ^ 2 • w) (t • y) := by
    dsimp only [F]
    rw [map_smul, hyperbolicLast_smul _ _ _ _ _ _ _ (hq x)]
  unfold hyperbolicChartIntegral
  simp_rw [he]
  have hy (x : E) (w : W) := integral_units_smul dy t (F x w)
  simp_rw [hy]
  have hw (x : E) := integral_comp_smul_of_nonneg dw (fun w => ∫ y, F x w y ∂dy)
    ((t : ℝ) ^ 2) (hR := sq_nonneg _)
  simp_rw [hw]
  rw [integral_smul, integral_comp_smul_of_nonneg dx (fun x => ∫ w, ∫ y, F x w y ∂dy ∂dw)
    (t : ℝ) (hR := ht.le), smul_comm]

/-- The factor compensating the unitary dilation is `tⁿ`, where `2n`
is the real dimension of the original space and `2d` is that of the algebra. -/
theorem hyperbolicChartIntegral_normalized {n d : ℕ}
    (hE : finrank ℝ E = 2 * n) (hW : finrank ℝ W = d)
    (t : ℝˣ) (ht : 0 < (t : ℝ)) (hq : ∀ x, q ((t : ℝ) • x) = (t : ℝ) ^ 2 • q x)
    (i : B) (φ : E → Bˣ → B → ℂ) :
    (t : ℝ) ^ n • σ.hyperbolicChartIntegral q j dx dw dy i
        (fun x y z => (t : ℝ) ^ (n + 2 * d) • φ ((t : ℝ) • x) (t • y) ((t : ℝ) • z)) =
      σ.hyperbolicChartIntegral q j dx dw dy ((t : ℝ) ^ 2 • i) φ := by
  have hlin (c : ℝ) (ψ : E → Bˣ → B → ℂ) :
      σ.hyperbolicChartIntegral q j dx dw dy i (fun x y z => c • ψ x y z) =
      c • σ.hyperbolicChartIntegral q j dx dw dy i ψ := by
    simp only [hyperbolicChartIntegral, integral_smul]
  rw [hlin _ (fun x y z => φ ((t : ℝ) • x) (t • y) ((t : ℝ) • z)),
    hyperbolicChartIntegral_dilate _ _ _ _ _ _ t ht hq, hE, hW,
    smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_mul,
    show n + (n + 2 * d) = 2 * n + 2 * d by omega, pow_add]
  rw [mul_right_comm, mul_inv_cancel_right₀ (pow_ne_zero _ ht.ne'),
    mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

section Test

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [dx.IsAddHaarMeasure]
  [BorelSpace W] [FiniteDimensional ℝ W] [dw.IsAddHaarMeasure]
  [MeasurableMul Bˣ] [dy.IsMulLeftInvariant] in
/-- A test separated in the chart variables has a prescribed dependence on the level. -/
theorem hyperbolicChartIntegral_test (hq : ∀ x, σ (q x) = q x) (hj : ∀ w, σ (j w) = -j w)
    (i : B) (hi : σ i = i) (f : E → Bˣ → B → ℂ) (κ : B → ℂ) :
    σ.hyperbolicChartIntegral q j dx dw dy i
      (fun x y z => κ (σ.hyperbolicValue q x y z) * f x y (σ.hyperbolicSkew y z)) =
      κ i * ∫ x, ∫ w, ∫ y, f x y (j w) ∂dy ∂dw ∂dx := by
  have h (x : E) (w : W) (y : Bˣ) := σ.hyperbolicValue_skew_last q i hi x (hq x) y (j w) (hj w)
  simp only [hyperbolicChartIntegral, fun x w y => (h x w y).1, fun x w y => (h x w y).2,
    integral_const_mul]

end Test

/-- Apply the Fourier bound to a coefficient given by a mass discrepancy
multiplied by a dilated real orbital integral on the hyperbolic chart. -/
theorem mass_eq_of_hyperbolicChartIntegral [TopologicalSpace B] [ContinuousSMul ℝ B]
    {I A : Type*} [Countable I] [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (χ : I → AddChar A Circle) (hinj : Function.Injective χ)
    (hmeas : ∀ b, Measurable fun a => (χ b a : ℂ))
    {n d : ℕ} (hE : finrank ℝ E = 2 * n) (hn : 0 < n) (hW : finrank ℝ W = d)
    (hq : ∀ x, σ (q x) = q x) (hj : ∀ w, σ (j w) = -j w)
    (hquad : ∀ (r : ℝ) x, q (r • x) = r ^ 2 • q x)
    (i : B) (hi : σ i = i) (f : E → Bˣ → B → ℂ) (κ : B → ℂ)
    (hf : (∫ x, ∫ w, ∫ y, f x y (j w) ∂dy ∂dw ∂dx) ≠ 0)
    (hκ : ContinuousAt κ 0) (hκ₀ : κ 0 ≠ 0)
    {T : Type*} {l : Filter T} [l.NeBot] (t : T → ℝˣ) (ht : ∀ s, 0 < (t s : ℝ))
    (ht₀ : Tendsto (fun s => (t s : ℝ)) l (𝓝 0))
    (c : T → I → ℂ) (hc : ∀ s, Summable fun b => ‖c s b‖)
    {M : ℝ} (hM : ∀ s a, ‖fiberSeries χ (c s) a‖ ≤ M)
    (b : I) {v u : ℝ}
    (hcoeff : ∀ s, c s b = ((v : ℂ) - u) * σ.hyperbolicChartIntegral q j dx dw dy i
      (fun x y z => (t s : ℝ) ^ (n + 2 * d) •
        (κ (σ.hyperbolicValue q ((t s : ℝ) • x) (t s • y) ((t s : ℝ) • z)) *
          f ((t s : ℝ) • x) (t s • y) (σ.hyperbolicSkew (t s • y) ((t s : ℝ) • z))))) :
    v = u := by
  let C := ∫ x, ∫ w, ∫ y, f x y (j w) ∂dy ∂dw ∂dx
  have hr : Tendsto (fun s => (((t s : ℝ) ^ n : ℝ) : ℂ)) l (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (ht₀.pow n).ofReal
  have hi₀ : Tendsto (fun s => (t s : ℝ) ^ 2 • i) l (𝓝 0) := by
    simpa using (ht₀.pow 2).smul_const i
  refine mass_eq_of_dilations μ χ hinj hmeas c hc hM b hr
    ((hκ.tendsto.comp hi₀).mul_const C) (mul_ne_zero hκ₀ hf) (Eventually.of_forall fun s => ?_)
  let φ : E → Bˣ → B → ℂ := fun x y z => κ (σ.hyperbolicValue q x y z) * f x y (σ.hyperbolicSkew y z)
  have hs := σ.hyperbolicChartIntegral_normalized q j dx dw dy hE hW (t s) (ht s) (hquad _) i φ
  rw [Complex.real_smul] at hs
  rw [hcoeff, mul_left_comm]
  refine congrArg (((v : ℂ) - u) * ·) (hs.trans ?_)
  exact σ.hyperbolicChartIntegral_test q j dx dw dy hq hj _ (by rw [apply_smul, hi]) f κ

end Langlands.Shimura.AlgebraInvolution
