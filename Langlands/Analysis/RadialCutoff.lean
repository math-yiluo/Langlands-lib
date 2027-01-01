import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The boundary pairing for smoothly cut off radial modes -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

namespace Langlands.Analysis

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Smooth extension of the pure mode at height zero. The radial coordinate
is measured from the truncation height. -/
def radialCutoff (t : ℂ) (b : B) (u : ℝ) : B :=
  (Real.smoothTransition (2 - u) : ℂ) • Complex.exp (t * u) • b

/-- The shifted one-dimensional Laplacian applied to a function. -/
def radialImage (q : ℝ) (f : ℝ → B) (u : ℝ) : B :=
  (q : ℂ) • f u - deriv (deriv f) u

namespace radialCutoff

variable (t : ℂ) (b : B)

theorem smooth : ContDiff ℝ ∞ (radialCutoff t b) := by
  have hc : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  have hw : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (2 - u)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  exact (hc.comp hw).smul ((contDiff_const.mul hc).cexp.smul contDiff_const)

theorem eq_exp {u : ℝ} (hu : u ≤ 1) : radialCutoff t b u = Complex.exp (t * u) • b := by
  rw [radialCutoff, Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one, one_smul]

@[simp] theorem zero : radialCutoff t b 0 = b := by simp [eq_exp t b (by norm_num : (0 : ℝ) ≤ 1)]

theorem vanish {u : ℝ} (hu : 2 ≤ u) : radialCutoff t b u = 0 := by
  rw [radialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero, zero_smul]

theorem deriv_eq {u : ℝ} (hu : u < 1) :
    deriv (radialCutoff t b) u = (t * Complex.exp (t * u)) • b := by
  have he : radialCutoff t b =ᶠ[𝓝 u] fun r => Complex.exp (t * r) • b := by
    filter_upwards [gt_mem_nhds hu] with r hr using eq_exp _ _ hr.le
  rw [he.deriv_eq]
  simpa [mul_comm] using
    ((((hasDerivAt_id' u).ofReal_comp.const_mul t).cexp).smul_const b).deriv

@[simp] theorem deriv_zero : deriv (radialCutoff t b) 0 = t • b := by
  simp [deriv_eq t b (by norm_num : (0 : ℝ) < 1)]

theorem image_eq {u : ℝ} (hu : u < 1) (q : ℝ) :
    radialImage q (radialCutoff t b) u = ((q : ℂ) - t ^ 2) • radialCutoff t b u := by
  have he : deriv (radialCutoff t b) =ᶠ[𝓝 u] fun r => (t * Complex.exp (t * r)) • b := by
    filter_upwards [gt_mem_nhds hu] with r hr using deriv_eq _ _ hr
  rw [radialImage, he.deriv_eq, eq_exp _ _ hu.le,
    (((((hasDerivAt_id' u).ofReal_comp.const_mul t).cexp).const_mul t).smul_const b).deriv,
    sub_smul, smul_smul, smul_smul]
  simp only [Complex.ofReal_one, mul_one, pow_two]
  ring_nf

theorem image_vanish {u : ℝ} (hu : 2 < u) (q : ℝ) :
    radialImage q (radialCutoff t b) u = 0 := by
  have he : radialCutoff t b =ᶠ[𝓝 u] fun _ => (0 : B) := by
    filter_upwards [lt_mem_nhds hu] with r hr using vanish _ _ hr.le
  rw [radialImage, he.deriv.deriv_eq, vanish _ _ hu.le]
  simp

end radialCutoff

theorem radialImage.smooth {f : ℝ → B} (hf : ContDiff ℝ ∞ f) (q : ℝ) :
    ContDiff ℝ ∞ (radialImage q f) :=
  (contDiff_const.smul hf).sub (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2

/-- A Wronskian calculation for two smooth vector-valued functions vanishing
at the upper endpoint. The common real potential cancels. -/
theorem radialImage.green {f g : ℝ → B} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A : ℝ} (hfA : f A = 0) (hgA : g A = 0) (q : ℝ) :
    (∫ u in (0 : ℝ)..A, ⟪radialImage q f u, g u⟫_ℂ) -
      (∫ u in (0 : ℝ)..A, ⟪f u, radialImage q g u⟫_ℂ) =
        ⟪deriv f 0, g 0⟫_ℂ - ⟪f 0, deriv g 0⟫_ℂ := by
  let W := fun u => ⟪f u, deriv g u⟫_ℂ - ⟪deriv f u, g u⟫_ℂ
  have h1 := ((radialImage.smooth hf q).continuous.inner (𝕜 := ℂ) hg.continuous).intervalIntegrable
    (0 : ℝ) A (μ := volume)
  have h2 := (hf.continuous.inner (𝕜 := ℂ) (radialImage.smooth hg q).continuous).intervalIntegrable
    (0 : ℝ) A (μ := volume)
  rw [← intervalIntegral.integral_sub h1 h2]
  have hd (u : ℝ) : HasDerivAt W (⟪radialImage q f u, g u⟫_ℂ - ⟪f u, radialImage q g u⟫_ℂ) u := by
    have df := contDiff_infty_iff_deriv.mp hf
    have dg := contDiff_infty_iff_deriv.mp hg
    have h := ((df.1 u).hasDerivAt.inner ℂ ((contDiff_infty_iff_deriv.mp dg.2).1 u).hasDerivAt).sub
      (((contDiff_infty_iff_deriv.mp df.2).1 u).hasDerivAt.inner ℂ (dg.1 u).hasDerivAt)
    convert h using 1
    simp only [radialImage, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (h1.sub h2)]
  simp [W, hfA, hgA]

/-- The skew part of the exterior pairing depends only on the rates and
boundary vectors. -/
theorem radialCutoff.green (q : ℝ) (s t : ℂ) (b c : B) :
    (∫ u in (0 : ℝ)..2, ⟪radialImage q (radialCutoff s b) u, radialCutoff t c u⟫_ℂ) -
      (∫ u in (0 : ℝ)..2, ⟪radialCutoff s b u, radialImage q (radialCutoff t c) u⟫_ℂ) =
        (conj s - t) * ⟪b, c⟫_ℂ := by
  rw [radialImage.green (smooth s b) (smooth t c) (vanish _ _ le_rfl) (vanish _ _ le_rfl)]
  simp [inner_smul_left, inner_smul_right, sub_mul]

end Langlands.Analysis
