import Langlands.Shimura.Unitary.HarrisBallHaar
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The radial density of the Harris ball -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin r)
local notation "B" => HarrisNegativeBall r

/-- The split coordinate of a point with Euclidean radius `‖z‖`. -/
def harrisBallRadius (z : B) : ℝ :=
  Real.artanh (Real.sqrt (harrisBallNormSq z.val))

private theorem measurable_artanh : Measurable Real.artanh := by
  unfold Real.artanh
  fun_prop

theorem measurable_harrisBallRadius : Measurable (harrisBallRadius (r := r)) :=
  measurable_artanh.comp
    (Real.continuous_sqrt.measurable.comp
      (continuous_harrisBallNormSq.measurable.comp measurable_subtype_coe))

/-- Radial density in the split coordinate, with the angular mass omitted. -/
def harrisBallRadialDensity (r : ℕ) (t : ℝ) : ℝ :=
  Real.sinh t ^ (2 * r - 1) * Real.cosh t

private theorem lintegral_radial_addHaar {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F ‖x‖ ∂ν =
      ν.toSphere univ * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (Module.finrank ℝ X - 1)) * F u := by
  let σ := ν.toSphere
  let m := Module.finrank ℝ X - 1
  let νr := Measure.volumeIoiPow m
  have hFprod : Measurable (fun p : sphere (0 : X) 1 × Ioi (0 : ℝ) => F p.2.val) :=
    hF.comp (measurable_subtype_coe.comp measurable_snd)
  calc
    (∫⁻ x, F ‖x‖ ∂ν) =
        ∫⁻ x : ({(0 : X)}ᶜ : Set X), F ‖x.val‖ ∂ν.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => F ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ p, F p.2.val ∂σ.prod νr := by
      simpa only [homeomorphUnitSphereProd_apply_snd_coe] using
        ν.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hFprod
    _ = σ univ * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ m) * F u := by
      rw [lintegral_prod _ hFprod.aemeasurable]
      change (∫⁻ _ : sphere (0 : X) 1, (∫⁻ u : Ioi (0 : ℝ), F u.val ∂νr) ∂σ) = _
      have hFsub : Measurable (fun u : Ioi (0 : ℝ) => F u.val) := hF.comp measurable_subtype_coe
      rw [lintegral_const, mul_comm, show νr =
        (Measure.comap Subtype.val volume).withDensity
          (fun u : Ioi (0 : ℝ) => ENNReal.ofReal (u.val ^ m)) from rfl,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hFsub]
      simp only [Pi.mul_apply,
        lintegral_subtype_comap measurableSet_Ioi (fun u : ℝ => ENNReal.ofReal (u ^ m) * F u)]

private theorem hasDerivAt_tanh (t : ℝ) :
    HasDerivAt Real.tanh (Real.cosh t ^ 2)⁻¹ t := by
  rw [show Real.tanh = (fun x => Real.sinh x / Real.cosh x) from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, one_div]

private theorem tanh_image_pos : Real.tanh '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, Real.tanh_lt_one t⟩
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos ((Real.sinh_pos_iff (x := t)).mpr ht) (Real.cosh_pos t)
  · intro hu
    exact ⟨Real.artanh u, Real.artanh_pos hu, Real.tanh_artanh ⟨by linarith [hu.1], hu.2⟩⟩

private theorem inv_one_sub_tanh_sq (t : ℝ) :
    (1 - Real.tanh t ^ 2)⁻¹ = Real.cosh t ^ 2 := by
  have hc : Real.cosh t ^ 2 ≠ 0 := pow_ne_zero _ (Real.cosh_pos t).ne'
  have he : 1 - Real.tanh t ^ 2 = (Real.cosh t ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← div_self hc, ← sub_div,
      Real.cosh_sq_sub_sinh_sq, one_div]
  rw [he, inv_inv]

private theorem harrisBallRadialDensity_jacobian (hr : 0 < r) (t : ℝ) :
    (Real.cosh t ^ 2)⁻¹ * (Real.tanh t ^ (2 * r - 1) * (1 - Real.tanh t ^ 2)⁻¹ ^ (r + 1)) =
      harrisBallRadialDensity r t := by
  rw [harrisBallRadialDensity, inv_one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh, div_pow,
    ← pow_mul, show 2 * (r + 1) = ((2 * r - 1) + 1) + 2 by omega, pow_add, pow_succ]
  field_simp (disch := positivity)
  rw [pow_succ]
  ring

private theorem lintegral_tanh_substitution (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (2 * r - 1) * (1 - u ^ 2)⁻¹ ^ (r + 1)) *
      f (Real.artanh u)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harrisBallRadialDensity r t) * f t := by
  rw [← tanh_image_pos, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t _ => (hasDerivAt_tanh t).hasDerivWithinAt) Real.tanh_injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), Real.artanh_tanh, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), harrisBallRadialDensity_jacobian hr]

/-- The pushforward by the split radius has density `sinh(t)^(2r-1) cosh(t)` on the positive ray. -/
theorem exists_harrisBallRadius_lintegral (hr : 0 < r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (harrisBallRadius z) ∂ballMeasureOnSubtype r =
        c * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harrisBallRadialDensity r t) * f t := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let e : V ≃L[ℝ] E := (WithLp.linearEquiv 2 ℝ V).symm.toContinuousLinearEquiv
  let ν : Measure E := Measure.map e volume
  let : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have hdim : Module.finrank ℝ E = 2 * r := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  have hnorm (z : V) : harrisBallNormSq z = ‖e z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [e, harrisBallNormSq, Complex.normSq_eq_norm_sq]
  refine ⟨ν.toSphere univ, ?_, measure_lt_top _ _, ?_⟩
  · rw [Measure.toSphere_apply_univ, hdim, CanonicallyOrderedAdd.mul_pos]
    exact ⟨by positivity, isOpen_ball.measure_pos ν (nonempty_ball.mpr one_pos)⟩
  intro f hf
  let F : ℝ → ℝ≥0∞ := (Iio (1 : ℝ)).indicator fun u =>
    ENNReal.ofReal ((1 - u ^ 2)⁻¹ ^ (r + 1)) * f (Real.artanh u)
  have hF : Measurable F :=
    ((by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal ((1 - u ^ 2)⁻¹ ^ (r + 1))).mul
      (hf.comp measurable_artanh)).indicator measurableSet_Iio
  let g (z : V) := f (Real.artanh (Real.sqrt (harrisBallNormSq z)))
  have hg : Measurable g := hf.comp (measurable_artanh.comp
    (Real.continuous_sqrt.measurable.comp continuous_harrisBallNormSq.measurable))
  calc
    (∫⁻ z, f (harrisBallRadius z) ∂ballMeasureOnSubtype r) = ∫⁻ z, g z ∂ballMeasure r :=
      measurePreserving_ballSubtype_val.lintegral_comp hg
    _ = ∫⁻ z, F ‖e z‖ := by
      rw [lintegral_ballMeasure hg, ← lintegral_indicator measurableSet_harrisNegativeBallSet]
      refine lintegral_congr fun z => ?_
      have hz : z ∈ harrisNegativeBallSet r ↔ ‖e z‖ ∈ Iio (1 : ℝ) := by
        rw [mem_harrisNegativeBallSet_iff, hnorm, mem_Iio, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
          one_pow]
      by_cases h : z ∈ harrisNegativeBallSet r
      · simp only [F, indicator_of_mem h, indicator_of_mem (hz.mp h)]
        rw [ballDensity, show g z = f (Real.artanh (Real.sqrt (harrisBallNormSq z))) from rfl,
          hnorm, Real.sqrt_sq (norm_nonneg _)]
      · simp only [F, indicator_of_notMem h, indicator_of_notMem (hz.not.mp h)]
    _ = ∫⁻ w, F ‖w‖ ∂ν :=
      (lintegral_map (hF.comp continuous_norm.measurable) e.continuous.measurable).symm
    _ = ν.toSphere univ * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (2 * r - 1)) * F u := by
      rw [lintegral_radial_addHaar ν hF, hdim]
    _ = ν.toSphere univ * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harrisBallRadialDensity r t) * f t := by
      rw [← lintegral_tanh_substitution hr f,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      congr 1
      refine lintegral_congr fun u => ?_
      by_cases h₀ : u ∈ Ioi (0 : ℝ)
      · by_cases h₁ : u ∈ Iio (1 : ℝ)
        · simp only [F, indicator_of_mem h₀,
            indicator_of_mem (show u ∈ Ioo (0 : ℝ) 1 from ⟨h₀, h₁⟩), indicator_of_mem h₁]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt h₀) _)]
        · simp only [F, indicator_of_mem h₀, indicator_of_notMem h₁, mul_zero,
            indicator_of_notMem (show u ∉ Ioo (0 : ℝ) 1 from fun hu => h₁ hu.2)]
      · rw [indicator_of_notMem h₀, indicator_of_notMem (fun hu => h₀ hu.1)]

/-- On the tail, the radial density is comparable to `exp (2r t)`. -/
theorem harrisBallRadialDensity_bounds (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      c * Real.exp (2 * (r : ℝ) * t) ≤ harrisBallRadialDensity r t ∧
        harrisBallRadialDensity r t ≤ Real.exp (2 * (r : ℝ) * t) := by
  let a := (1 - Real.exp (-2)) / 2
  let m := 2 * r - 1
  have hExp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨a ^ m / 2, by positivity, fun t ht => ?_⟩
  have hneg : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  have hneg' : Real.exp (-t) ≤ Real.exp (-2) * Real.exp t := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hs₀ : a * Real.exp t ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    dsimp [a]
    linarith
  have hs₁ : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos t, Real.exp_pos (-t)]
  have hc₀ : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have hc₁ : Real.cosh t ≤ Real.exp t := by rw [Real.cosh_eq]; linarith
  have hpow : Real.exp t ^ m * Real.exp t = Real.exp (2 * (r : ℝ) * t) := by
    rw [← pow_succ, show m + 1 = 2 * r by dsimp [m]; omega, ← Real.exp_nat_mul]
    push_cast
    rfl
  have hs : 0 ≤ Real.sinh t := ((Real.sinh_pos_iff (x := t)).mpr (by linarith)).le
  constructor
  · calc
      a ^ m / 2 * Real.exp (2 * (r : ℝ) * t) = (a * Real.exp t) ^ m * (Real.exp t / 2) := by
        rw [← hpow, mul_pow]
        ring
      _ ≤ harrisBallRadialDensity r t :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hs₀ _) hc₀ (by positivity) (pow_nonneg hs _)
  · exact (mul_le_mul (pow_le_pow_left₀ hs hs₁ _) hc₁ (Real.cosh_pos _).le
      (by positivity)).trans_eq hpow

end Langlands.Shimura
