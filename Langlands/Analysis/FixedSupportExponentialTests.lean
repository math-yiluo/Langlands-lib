import Langlands.Analysis.EllipticPlaneWaveTests
import Langlands.Analysis.FixedSupportTestSmoothness
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Exponential tests with fixed support -/

open Function Set TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.Analysis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

private def exponentialFamily (a : E → ℂ) (χ : 𝓓_{K}(E, ℂ)) (j : ℕ)
    (q : ℂ × E) : ℂ :=
  (a q.2) ^ j * Complex.exp (q.1 * a q.2) * χ q.2

private theorem contDiff_exponentialFamily {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (χ : 𝓓_{K}(E, ℂ)) (j : ℕ) :
    ContDiff ℝ ∞ (exponentialFamily a χ j) :=
  ((ha.comp contDiff_snd).pow j |>.mul
    (contDiff_fst.mul (ha.comp contDiff_snd)).cexp).mul (χ.contDiff.comp contDiff_snd)

private theorem exponentialFamily_zero (a : E → ℂ) (χ : 𝓓_{K}(E, ℂ)) (j : ℕ)
    (z : ℂ) (x : E) (hx : x ∉ (K : Set E)) : exponentialFamily a χ j (z, x) = 0 := by
  simp [exponentialFamily, χ.zero_on_compl hx]

/-- Multiply a fixed-support test by a power of an amplitude and its complex exponential. -/
def fixedSupportExponentialTest {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (χ : 𝓓_{K}(E, ℂ))
    (j : ℕ) (z : ℂ) : 𝓓_{K}(E, ℂ) :=
  fixedSupportTestSlice (contDiff_exponentialFamily ha χ j) (exponentialFamily_zero a χ j) z

@[simp]
theorem fixedSupportExponentialTest_apply {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (χ : 𝓓_{K}(E, ℂ)) (j : ℕ) (z : ℂ) (x : E) :
    fixedSupportExponentialTest ha χ j z x = (a x) ^ j * Complex.exp (z * a x) * χ x :=
  rfl

variable [FiniteDimensional ℝ E]

/-- Differentiating the exponential pairing multiplies the test by the amplitude. -/
theorem hasDerivAt_fixedSupportExponentialPairing {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (χ : 𝓓_{K}(E, ℂ)) (T : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ) (j : ℕ) (z : ℂ) :
    HasDerivAt (fun y => T (fixedSupportExponentialTest ha χ j y))
      (T (fixedSupportExponentialTest ha χ (j + 1) z)) z := by
  let g := fixedSupportExponentialTest ha χ (j + 1) z
  let H := exponentialFamily a χ j
  have hH : ContDiff ℝ ∞ H := contDiff_exponentialFamily ha χ j
  have hpartial (x : E) (v : ℂ) : fderiv ℝ H (z, x) (v, 0) = v * g x := by
    have hc : HasDerivAt (fun y : ℂ => H (y, x)) (g x) z := by
      have he := ((hasDerivAt_id' z).mul_const (a x)).cexp
      change HasDerivAt (fun y : ℂ => (a x) ^ j * Complex.exp (y * a x) * χ x)
        ((a x) ^ (j + 1) * Complex.exp (z * a x) * χ x) z
      refine ((he.const_mul ((a x) ^ j)).mul_const (χ x)).congr_deriv ?_
      simp only [pow_succ, one_mul]
      ring
    have hline := (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z) |>.prodMk
      (hasFDerivAt_const x z)
    have hd := (hH.differentiable (by simp) (z, x)).hasFDerivAt.comp z hline
    have he := hd.unique (hc.hasFDerivAt.restrictScalars ℝ)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) he
  let D := (ContinuousLinearMap.id ℂ ℂ).smulRight (T g)
  have hreal := hasFDerivAt_fixedSupportTestPairing hH (exponentialFamily_zero a χ j)
    (T.restrictScalars ℝ) z
  have hcomplex : HasFDerivAt (fun y => T (fixedSupportExponentialTest ha χ j y)) D z := by
    refine hasFDerivAt_of_restrictScalars ℝ hreal ?_
    ext v
    change v * T g = fixedSupportTestPairingFDeriv hH (exponentialFamily_zero a χ j)
      (T.restrictScalars ℝ) z v
    rw [fixedSupportTestPairingFDeriv_apply hH (exponentialFamily_zero a χ j)
      (T.restrictScalars ℝ) z v (v • g) (fun x => (hpartial x v).symm)]
    exact (T.map_smul v g).symm
  simpa [D, g] using hcomplex.hasDerivAt

/-- If the positive powers of a real covector all pair to zero against a
    fixed cutoff, the plane wave has the same pairing as the cutoff. -/
theorem fixedSupportPlaneWave_pairing_eq_of_moments (χ : 𝓓_{K}(E, ℂ))
    (T : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ) (ξ : E →L[ℝ] ℝ)
    (hmom : ∀ j : ℕ, 0 < j → T
      (fixedSupportExponentialTest (Complex.ofRealCLM.contDiff.comp ξ.contDiff) χ j 0) = 0) :
    T (fixedSupportPlaneWaveTest ξ χ) = T χ := by
  let a (x : E) := (ξ x : ℂ)
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp ξ.contDiff
  let f (j : ℕ) (z : ℂ) := T (fixedSupportExponentialTest ha χ j z)
  let g (z : ℂ) := f 0 z - T χ
  have hf (j : ℕ) (z : ℂ) : HasDerivAt (f j) (f (j + 1) z) z :=
    hasDerivAt_fixedSupportExponentialPairing ha χ T j z
  have hχ : fixedSupportExponentialTest ha χ 0 0 = χ := by
    ext x
    simp
  have hd : Differentiable ℂ g := fun z => ((hf 0 z).sub_const (T χ)).differentiableAt
  have han (z : ℂ) : AnalyticAt ℂ g z := hd.analyticAt z
  have hiter (j : ℕ) : iteratedDeriv (j + 1) g = f (j + 1) := by
    induction j with
    | zero =>
      rw [iteratedDeriv_succ, iteratedDeriv_zero]
      exact funext fun z => ((hf 0 z).sub_const (T χ)).deriv
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun z => (hf (j + 1) z).deriv
  have hord : analyticOrderAt g 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun j =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0)).mpr fun i _ => ?_
    cases i with
    | zero => simp [g, f, hχ]
    | succ i =>
      rw [hiter]
      exact hmom _ (Nat.succ_pos i)
  have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 han).mp hord
  have hwave : fixedSupportExponentialTest ha χ 0 Complex.I = fixedSupportPlaneWaveTest ξ χ := by
    ext x
    simp [planeWave, a]
  exact sub_eq_zero.mp (show T (fixedSupportPlaneWaveTest ξ χ) - T χ = 0 from
    calc
      _ = g Complex.I := by rw [← hwave]
      _ = 0 := congrFun hzero Complex.I)

end

end Langlands.Analysis
