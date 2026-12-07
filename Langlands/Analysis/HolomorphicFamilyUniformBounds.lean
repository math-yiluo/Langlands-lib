import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Uniform bounds for linear families of holomorphic functions

Let `X` be a complex Banach space, `Z ⊆ ℂ` open and `q ↦ e q` a linear map from `X` to the
functions holomorphic on `Z` (`IsLinearHolomorphicFamilyOn e Z`). This file proves three uniform
boundedness principles for such families, all by applying the Banach–Steinhaus theorem or the
Baire category theorem to Taylor coefficients.

* `IsLinearHolomorphicFamilyOn.hasLocalUniformBound_of_isPreconnected`: if `Z` is preconnected
  and the evaluations `q ↦ e q w` are bounded by `C ‖q‖` uniformly for `w` near one point of `Z`,
  the same holds near every point of `Z`.
* `IsLinearHolomorphicFamilyOn.exists_bounded_extension`: if moreover such bounds hold near every
  point of `Z`, a point `z₀ ∉ Z` is adherent to `Z`, and every single `e q` extends
  holomorphically across `z₀`, then the extensions form, on one disc about `z₀` independent of
  `q`, a linear family that is bounded by `C ‖q‖`.
* `hasDerivAt_clm_apply_of_bounded`: if continuous linear functionals `L z` are uniformly bounded
  near `z₀` and depend holomorphically on `z` pointwise, then `z ↦ L z (q z)` is differentiable
  whenever `q` is.

It also proves that a convex open subset of `ℂ` minus a finite set is preconnected
(`isPreconnected_convex_diff_finite`), the connectedness these principles are applied with.
-/

noncomputable section

open Complex Metric Set Filter Topology Asymptotics
open scoped NNReal ENNReal Real

set_option autoImplicit false

namespace Langlands.Analysis.HolomorphicFamily

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Cauchy estimate: a bound `M` for `f` on the circle of radius `R` about `c` bounds the
`n`-th coefficient of the Cauchy power series by `M R⁻ⁿ`. -/
theorem norm_cauchyPowerSeries_le_of_sphere {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖cauchyPowerSeries f c R n‖ ≤ M * R⁻¹ ^ n := by
  have hint : (∫ θ : ℝ in 0..2 * π, ‖f (circleMap c R θ)‖) ≤ M * (2 * π) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * π) (C := M) (f := fun θ => ‖f (circleMap c R θ)‖) (fun θ _ => by
        rw [norm_norm]
        exact hM _ (circleMap_mem_sphere c hR.le θ))
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
  calc ‖cauchyPowerSeries f c R n‖
      ≤ ((2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖f (circleMap c R θ)‖) * |R|⁻¹ ^ n :=
        norm_cauchyPowerSeries_le f c R n
    _ ≤ M * R⁻¹ ^ n := by
      rw [abs_of_pos hR]
      gcongr
      calc (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖f (circleMap c R θ)‖
          ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
        _ = M := by field_simp

/-- A function holomorphic on a closed disc of positive real radius is the sum of its Cauchy
power series on the open disc. -/
theorem hasFPowerSeriesOnBall_cauchyPowerSeries {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    HasFPowerSeriesOnBall f (cauchyPowerSeries f c R) c (ENNReal.ofReal R) := by
  lift R to ℝ≥0 using hR.le
  simpa using hf.hasFPowerSeriesOnBall (by exact_mod_cast hR)

/-- Two functions agreeing near `c` and holomorphic on closed discs about `c` have the same
Cauchy power series at `c`, whatever the radii. -/
theorem cauchyPowerSeries_eq_of_eventuallyEq {f g : ℂ → ℂ} {c : ℂ} {R R' : ℝ} (hR : 0 < R)
    (hR' : 0 < R') (hf : DifferentiableOn ℂ f (closedBall c R))
    (hg : DifferentiableOn ℂ g (closedBall c R')) (hfg : f =ᶠ[𝓝 c] g) :
    cauchyPowerSeries f c R = cauchyPowerSeries g c R' :=
  ((hasFPowerSeriesOnBall_cauchyPowerSeries hR hf).hasFPowerSeriesAt.congr hfg).eq_formalMultilinearSeries
    (hasFPowerSeriesOnBall_cauchyPowerSeries hR' hg).hasFPowerSeriesAt

/-- A Cauchy coefficient evaluated on a constant vector: `pₙ(y, …, y) = yⁿ pₙ(1, …, 1)`. -/
theorem cauchyPowerSeries_apply_const (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) (y : ℂ) :
    cauchyPowerSeries f c R n (fun _ => y) = y ^ n * cauchyPowerSeries f c R n (fun _ => 1) := by
  simp [smul_eq_mul]

/-- The scalar coefficient `pₙ(1, …, 1)` is bounded by the norm of `pₙ`. -/
theorem norm_cauchyPowerSeries_apply_one_le (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) :
    ‖cauchyPowerSeries f c R n (fun _ => 1)‖ ≤ ‖cauchyPowerSeries f c R n‖ := by
  simp

/-- The Cauchy coefficients have the norm of their value at `(1, …, 1)`. -/
theorem norm_cauchyPowerSeries_eq (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) :
    ‖cauchyPowerSeries f c R n‖ = ‖cauchyPowerSeries f c R n (fun _ => 1)‖ := by
  simp [cauchyPowerSeries, ContinuousMultilinearMap.norm_mkPiRing]

/-- **Extension by the Taylor series.** Let `f` be holomorphic on a closed disc about `c` and let
its Taylor coefficients at `c` satisfy `‖aₙ‖ ≤ K R⁻ⁿ`. Then the Taylor series of `f` at `c` is
holomorphic on the disc of radius `R` about `c`, agrees with `f` near `c`, and is bounded by `3K`
on the disc of radius `2R/3`. -/
theorem exists_extension_of_coeff_bound {f : ℂ → ℂ} {c : ℂ} {r R K : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall c r))
    (hK : ∀ n, ‖cauchyPowerSeries f c r n (fun _ => 1)‖ ≤ K * R⁻¹ ^ n) :
    DifferentiableOn ℂ (fun w => (cauchyPowerSeries f c r).sum (w - c)) (ball c R) ∧
      (fun w => (cauchyPowerSeries f c r).sum (w - c)) =ᶠ[𝓝 c] f ∧
      ∀ w ∈ ball c (2 / 3 * R), ‖(cauchyPowerSeries f c r).sum (w - c)‖ ≤ 3 * K := by
  have hrad : ENNReal.ofReal R ≤ (cauchyPowerSeries f c r).radius :=
    (cauchyPowerSeries f c r).le_radius_of_bound K (r := R.toNNReal) fun n => by
      rw [Real.coe_toNNReal R hR.le, norm_cauchyPowerSeries_eq]
      calc ‖cauchyPowerSeries f c r n (fun _ => 1)‖ * R ^ n ≤ K * R⁻¹ ^ n * R ^ n := by
            gcongr; exact hK n
        _ = K := by rw [inv_pow]; field_simp
  have hpos : 0 < (cauchyPowerSeries f c r).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hR) hrad
  have hps := (cauchyPowerSeries f c r).hasFPowerSeriesOnBall hpos
  have hmem : ∀ w ∈ ball c R,
      w - c ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries f c r).radius := fun w hw => by
    refine Metric.eball_subset_eball hrad ?_
    rw [Metric.eball_ofReal, mem_ball, dist_zero_right, ← dist_eq_norm]; exact hw
  refine ⟨fun w hw => ?_, ?_, fun w hw => ?_⟩
  · exact ((hps.analyticAt_of_mem (hmem w hw)).differentiableAt.comp w
      (differentiableAt_id.sub_const c)).differentiableWithinAt
  · have hf' := hasFPowerSeriesOnBall_cauchyPowerSeries hr hf
    filter_upwards [ball_mem_nhds c hr] with w hw
    have hy : w - c ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
      rw [Metric.eball_ofReal, mem_ball, dist_zero_right, ← dist_eq_norm]; exact hw
    have h := hf'.sum hy
    rw [show c + (w - c) = w by ring] at h
    exact h.symm
  · have hsum := hps.hasSum (hmem w (ball_subset_ball (by linarith) hw))
    rw [zero_add] at hsum
    have hw' : ‖w - c‖ ≤ 2 / 3 * R := by rw [← dist_eq_norm]; exact (mem_ball.1 hw).le
    have hgeom : HasSum (fun n : ℕ => K * (2 / 3 : ℝ) ^ n) (3 * K) := by
      have h := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
        (by norm_num)).mul_left K
      rw [show (1 - (2 / 3 : ℝ))⁻¹ = 3 by norm_num, mul_comm] at h
      exact h
    refine hsum.norm_le_of_bounded hgeom fun n => ?_
    rw [cauchyPowerSeries_apply_const, norm_mul, norm_pow]
    calc ‖w - c‖ ^ n * ‖cauchyPowerSeries f c r n (fun _ => 1)‖
        ≤ (2 / 3 * R) ^ n * (K * R⁻¹ ^ n) := by gcongr; exact hK n
      _ = K * (2 / 3) ^ n := by rw [mul_pow, inv_pow]; field_simp

/-- `q ↦ e q` is a linear family of functions holomorphic on `Z`: it is additive and homogeneous
at every point of `Z`, and every `e q` is holomorphic on `Z`. -/
structure IsLinearHolomorphicFamilyOn (e : X → ℂ → ℂ) (Z : Set ℂ) : Prop where
  add : ∀ q₁ q₂, ∀ z ∈ Z, e (q₁ + q₂) z = e q₁ z + e q₂ z
  smul : ∀ (a : ℂ) q, ∀ z ∈ Z, e (a • q) z = a * e q z
  differentiableOn : ∀ q, DifferentiableOn ℂ (e q) Z

/-- The evaluations of `e` are bounded uniformly near `z`: there are `ε > 0` and `C` with
`‖e q w‖ ≤ C ‖q‖` for every `q` and every `w` in the disc of radius `ε` about `z`. -/
def HasLocalUniformBound (e : X → ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ ε > 0, ∃ C : ℝ, ∀ q, ∀ w ∈ ball z ε, ‖e q w‖ ≤ C * ‖q‖

variable {e : X → ℂ → ℂ} {Z : Set ℂ}

namespace IsLinearHolomorphicFamilyOn

/-- The evaluation at a point of `Z` where it is bounded, as a continuous linear functional. -/
def evalCLM (he : IsLinearHolomorphicFamilyOn e Z) {w : ℂ} (hw : w ∈ Z) (C : ℝ)
    (hC : ∀ q, ‖e q w‖ ≤ C * ‖q‖) : X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun q => e q w
      map_add' := fun q₁ q₂ => he.add q₁ q₂ w hw
      map_smul' := fun a q => by simp [he.smul a q w hw] }
    C hC

@[simp]
theorem evalCLM_apply (he : IsLinearHolomorphicFamilyOn e Z) {w : ℂ} (hw : w ∈ Z) (C : ℝ)
    (hC : ∀ q, ‖e q w‖ ≤ C * ‖q‖) (q : X) : he.evalCLM hw C hC q = e q w :=
  rfl

/-- The `n`-th Cauchy coefficient at `c` on the circle of radius `R`, as a continuous linear
functional on `X`, when the evaluations are bounded by `C ‖q‖` on that circle. -/
def coeffCLM (he : IsLinearHolomorphicFamilyOn e Z) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcl : closedBall c R ⊆ Z) (C : ℝ) (hC : ∀ q, ∀ w ∈ sphere c R, ‖e q w‖ ≤ C * ‖q‖) (n : ℕ) :
    X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun q => cauchyPowerSeries (e q) c R n (fun _ => 1)
      map_add' := fun q₁ q₂ => by
        have hball : ball c R ∈ 𝓝 c := ball_mem_nhds c hR
        have hd : ∀ q, DifferentiableOn ℂ (e q) (closedBall c R) :=
          fun q => (he.differentiableOn q).mono hcl
        have heq : e (q₁ + q₂) =ᶠ[𝓝 c] e q₁ + e q₂ :=
          Filter.eventually_of_mem hball fun w hw =>
            he.add q₁ q₂ w (hcl (ball_subset_closedBall hw))
        have h := ((hasFPowerSeriesOnBall_cauchyPowerSeries hR (hd (q₁ + q₂))).hasFPowerSeriesAt
          ).eq_formalMultilinearSeries
          (((hasFPowerSeriesOnBall_cauchyPowerSeries hR (hd q₁)).add
            (hasFPowerSeriesOnBall_cauchyPowerSeries hR (hd q₂))).hasFPowerSeriesAt.congr
            heq.symm)
        rw [h]
        rfl
      map_smul' := fun a q => by
        have hball : ball c R ∈ 𝓝 c := ball_mem_nhds c hR
        have hd : ∀ q, DifferentiableOn ℂ (e q) (closedBall c R) :=
          fun q => (he.differentiableOn q).mono hcl
        have heq : e (a • q) =ᶠ[𝓝 c] fun w => a • e q w :=
          Filter.eventually_of_mem hball fun w hw => by
            simpa [smul_eq_mul] using he.smul a q w (hcl (ball_subset_closedBall hw))
        have h := ((hasFPowerSeriesOnBall_cauchyPowerSeries hR (hd (a • q))).hasFPowerSeriesAt
          ).eq_formalMultilinearSeries
          (((hasFPowerSeriesOnBall_cauchyPowerSeries hR (hd q)).const_smul (c := a)
            ).hasFPowerSeriesAt.congr heq.symm)
        rw [h]
        rfl }
    (C * R⁻¹ ^ n) fun q => by
      have h := (norm_cauchyPowerSeries_apply_one_le (e q) c R n).trans
        (norm_cauchyPowerSeries_le_of_sphere (f := e q) hR (fun w hw => hC q w hw) n)
      calc ‖cauchyPowerSeries (e q) c R n (fun _ => 1)‖ ≤ C * ‖q‖ * R⁻¹ ^ n := h
        _ = C * R⁻¹ ^ n * ‖q‖ := by ring

@[simp]
theorem coeffCLM_apply (he : IsLinearHolomorphicFamilyOn e Z) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcl : closedBall c R ⊆ Z) (C : ℝ) (hC : ∀ q, ∀ w ∈ sphere c R, ‖e q w‖ ≤ C * ‖q‖) (n : ℕ)
    (q : X) : he.coeffCLM hR hcl C hC n q = cauchyPowerSeries (e q) c R n (fun _ => 1) :=
  rfl

/-- **Uniform boundedness on a disc.** If every evaluation at a point of a closed disc inside `Z`
is a bounded functional, the evaluations are bounded uniformly near the centre. -/
theorem hasLocalUniformBound_of_pointwise [CompleteSpace X] (he : IsLinearHolomorphicFamilyOn e Z)
    {z : ℂ} {ε : ℝ} (hε : 0 < ε) (hcl : closedBall z ε ⊆ Z)
    (hpt : ∀ w ∈ closedBall z ε, ∃ C : ℝ, ∀ q, ‖e q w‖ ≤ C * ‖q‖) :
    HasLocalUniformBound e z := by
  choose! C hC using hpt
  let g : closedBall z ε → X →L[ℂ] ℂ := fun w => he.evalCLM (hcl w.2) (C w) (hC w w.2)
  have hbdd : ∀ q, ∃ M, ∀ w, ‖g w q‖ ≤ M := by
    intro q
    obtain ⟨M, hM⟩ := (isCompact_closedBall z ε).exists_bound_of_continuousOn
      ((he.differentiableOn q).mono hcl).continuousOn
    exact ⟨M, fun w => hM w w.2⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hbdd
  refine ⟨ε, hε, C', fun q w hw => ?_⟩
  calc ‖e q w‖ = ‖g ⟨w, ball_subset_closedBall hw⟩ q‖ := rfl
    _ ≤ ‖g ⟨w, ball_subset_closedBall hw⟩‖ * ‖q‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C' * ‖q‖ := by gcongr; exact hC' _

/-- A point of an open `Z` adherent to the points with a local uniform bound has one. -/
theorem hasLocalUniformBound_of_mem_closure [CompleteSpace X]
    (he : IsLinearHolomorphicFamilyOn e Z) (hZo : IsOpen Z) {z₁ : ℂ} (hz₁ : z₁ ∈ Z)
    (hcl : z₁ ∈ closure {z | HasLocalUniformBound e z}) : HasLocalUniformBound e z₁ := by
  obtain ⟨ρ, hρ, hρZ⟩ := Metric.isOpen_iff.1 hZo z₁ hz₁
  set R := ρ / 4 with hR_def
  have hR : 0 < R := by positivity
  obtain ⟨z₂, hz₂S, hz₂⟩ := Metric.mem_closure_iff.1 hcl (R / 2) (by positivity)
  obtain ⟨ε₂, hε₂, C₂, hC₂⟩ := hz₂S
  set r := min (ε₂ / 2) R with hr_def
  have hr : 0 < r := lt_min (by positivity) hR
  have hRZ : closedBall z₂ R ⊆ Z := fun w hw => hρZ (by
    rw [mem_ball]; rw [mem_closedBall] at hw
    rw [dist_comm] at hz₂
    linarith [dist_triangle w z₂ z₁])
  have hrZ : closedBall z₂ r ⊆ Z := (closedBall_subset_closedBall (min_le_right _ _)).trans hRZ
  have hsph : ∀ q, ∀ w ∈ sphere z₂ r, ‖e q w‖ ≤ C₂ * ‖q‖ := fun q w hw => hC₂ q w (by
    rw [mem_sphere] at hw; rw [mem_ball, hw]
    have : r ≤ ε₂ / 2 := min_le_left _ _
    linarith)
  have hcoef : ∀ q n, he.coeffCLM hr hrZ C₂ hsph n q =
      cauchyPowerSeries (e q) z₂ R n (fun _ => 1) := by
    intro q n
    rw [coeffCLM_apply, cauchyPowerSeries_eq_of_eventuallyEq hr hR
      ((he.differentiableOn q).mono hrZ) ((he.differentiableOn q).mono hRZ) EventuallyEq.rfl]
  let g : ℕ → X →L[ℂ] ℂ := fun n => ((R ^ n : ℝ) : ℂ) • he.coeffCLM hr hrZ C₂ hsph n
  have hg_apply : ∀ q n, ‖g n q‖ = R ^ n * ‖cauchyPowerSeries (e q) z₂ R n (fun _ => 1)‖ := by
    intro q n
    simp only [g, smul_apply, hcoef, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hR.le n)]
  have hg : ∀ q, ∃ M, ∀ n, ‖g n q‖ ≤ M := by
    intro q
    obtain ⟨M, hM⟩ := (isCompact_sphere z₂ R).exists_bound_of_continuousOn
      ((he.differentiableOn q).mono (sphere_subset_closedBall.trans hRZ)).continuousOn
    refine ⟨M, fun n => ?_⟩
    have h := (norm_cauchyPowerSeries_apply_one_le (e q) z₂ R n).trans
      (norm_cauchyPowerSeries_le_of_sphere hR hM n)
    rw [hg_apply]
    calc R ^ n * ‖cauchyPowerSeries (e q) z₂ R n (fun _ => 1)‖ ≤ R ^ n * (M * R⁻¹ ^ n) := by
          gcongr
      _ = M := by rw [inv_pow]; field_simp
  obtain ⟨C', hC'⟩ := banach_steinhaus hg
  have hcoef_le : ∀ q n, ‖cauchyPowerSeries (e q) z₂ R n (fun _ => 1)‖ ≤
      C' * ‖q‖ * R⁻¹ ^ n := by
    intro q n
    have h := ((g n).le_opNorm q).trans (mul_le_mul_of_nonneg_right (hC' n) (norm_nonneg q))
    rw [hg_apply] at h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨R / 2 - dist z₁ z₂, sub_pos.2 hz₂, 2 * C', fun q w hw => ?_⟩
  have hw₂ : dist w z₂ < R / 2 := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z₁ z₂]
  have hps := hasFPowerSeriesOnBall_cauchyPowerSeries hR ((he.differentiableOn q).mono hRZ)
  have hy : w - z₂ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    rw [Metric.eball_ofReal, mem_ball, dist_zero_right, ← dist_eq_norm]; linarith
  have hsum := hps.hasSum hy
  have hw' : z₂ + (w - z₂) = w := by ring
  rw [hw'] at hsum
  have hgeom : HasSum (fun n : ℕ => C' * ‖q‖ * ((1 : ℝ) / 2) ^ n) (C' * ‖q‖ * 2) :=
    hasSum_geometric_two.mul_left _
  have hle := hsum.norm_le_of_bounded hgeom fun n => by
    rw [cauchyPowerSeries_apply_const, norm_mul, norm_pow]
    calc ‖w - z₂‖ ^ n * ‖cauchyPowerSeries (e q) z₂ R n (fun _ => 1)‖
        ≤ (R / 2) ^ n * (C' * ‖q‖ * R⁻¹ ^ n) := by
          gcongr
          · rw [← dist_eq_norm]; exact hw₂.le
          · exact hcoef_le q n
      _ = C' * ‖q‖ * ((1 : ℝ) / 2) ^ n := by
          rw [div_pow, inv_pow, one_div_pow]; field_simp
  linarith

end IsLinearHolomorphicFamilyOn

omit [NormedSpace ℂ X] in
/-- The points with a local uniform bound form an open set. -/
theorem isOpen_setOf_hasLocalUniformBound (e : X → ℂ → ℂ) :
    IsOpen {z | HasLocalUniformBound e z} := by
  rw [Metric.isOpen_iff]
  rintro z ⟨ε, hε, C, hC⟩
  refine ⟨ε, hε, fun w hw => ?_⟩
  rw [mem_ball] at hw
  refine ⟨ε - dist w z, sub_pos.2 hw, C, fun q v hv => hC q v ?_⟩
  rw [mem_ball] at hv ⊢
  linarith [dist_triangle v w z]

/-- **Propagation of uniform bounds.** On an open preconnected `Z`, a local uniform bound at one
point of `Z` gives one at every point of `Z`. -/
theorem IsLinearHolomorphicFamilyOn.hasLocalUniformBound_of_isPreconnected [CompleteSpace X]
    (he : IsLinearHolomorphicFamilyOn e Z) (hZo : IsOpen Z) (hZc : IsPreconnected Z) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Z) (h₀ : HasLocalUniformBound e z₀) : ∀ z ∈ Z, HasLocalUniformBound e z :=
  hZc.subset_of_closure_inter_subset (isOpen_setOf_hasLocalUniformBound e) ⟨z₀, hz₀, h₀⟩
    fun _ hz => he.hasLocalUniformBound_of_mem_closure hZo hz.2 hz.1

omit [NormedSpace ℂ X] in
/-- A local uniform bound at a point `c` of an open `Z` gives a circle about `c`, bounding a
closed disc inside `Z`, on which the evaluations are uniformly bounded. -/
theorem exists_sphere_bound (hZo : IsOpen Z) {c : ℂ} (hc : c ∈ Z)
    (h : HasLocalUniformBound e c) :
    ∃ r > 0, closedBall c r ⊆ Z ∧ ∃ C : ℝ, ∀ q, ∀ w ∈ sphere c r, ‖e q w‖ ≤ C * ‖q‖ := by
  obtain ⟨ε, hε, C, hC⟩ := h
  obtain ⟨ρ, hρ, hρZ⟩ := Metric.isOpen_iff.1 hZo c hc
  refine ⟨min (ε / 2) (ρ / 2), lt_min (by positivity) (by positivity), ?_, C,
    fun q w hw => hC q w ?_⟩
  · exact (closedBall_subset_closedBall (min_le_right _ _)).trans
      ((closedBall_subset_ball (by linarith)).trans hρZ)
  · rw [mem_sphere] at hw; rw [mem_ball, hw]
    have := min_le_left (ε / 2) (ρ / 2)
    linarith

/-- **Uniform extension across a boundary point.** Let `e` be a linear family of functions
holomorphic on an open `Z`, with local uniform bounds at every point of `Z`, and let
`z₀ ∉ Z` be adherent to `Z`. Suppose every disc meets `Z` in a preconnected set, and every `e q`
extends holomorphically to some disc about `z₀`. Then on one disc about `z₀`, independent of `q`,
there is a linear family of holomorphic functions, uniformly bounded, agreeing with `e` on `Z`.

The proof applies the Baire category theorem to the sets of `q` whose Taylor coefficients at
points `cⱼ → z₀` of `Z` satisfy Cauchy bounds at radius `3 |cⱼ - z₀|`. -/
theorem IsLinearHolomorphicFamilyOn.exists_bounded_extension [CompleteSpace X]
    (he : IsLinearHolomorphicFamilyOn e Z) (hZo : IsOpen Z)
    (hbd : ∀ z ∈ Z, HasLocalUniformBound e z) (hZconn : ∀ c s, IsPreconnected (ball c s ∩ Z))
    {z₀ : ℂ} (hz₀ : z₀ ∉ Z) (hz₀cl : z₀ ∈ closure Z)
    (hext : ∀ q, ∃ ρ > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball z₀ ρ) ∧
      ∀ w ∈ ball z₀ ρ ∩ Z, G w = e q w) :
    ∃ ρ > 0, ∃ Ψ : X → ℂ → ℂ, IsLinearHolomorphicFamilyOn Ψ (ball z₀ ρ) ∧
      (∃ C : ℝ, ∀ q, ∀ w ∈ ball z₀ ρ, ‖Ψ q w‖ ≤ C * ‖q‖) ∧
      ∀ q, ∀ w ∈ ball z₀ ρ ∩ Z, Ψ q w = e q w := by
  obtain ⟨c, hcZ, hc⟩ := mem_closure_iff_seq_limit.1 hz₀cl
  choose r hr hrZ C hC using fun j => exists_sphere_bound hZo (hcZ j) (hbd _ (hcZ j))
  have hδ : ∀ j, 0 < dist (c j) z₀ := fun j => dist_pos.2 fun h => hz₀ (h ▸ hcZ j)
  let T : ℕ → ℕ → X →L[ℂ] ℂ := fun j n => he.coeffCLM (hr j) (hrZ j) (C j) (hC j) n
  let A : ℕ × ℕ → Set X := fun jm =>
    {q | ∀ n, ‖T jm.1 n q‖ ≤ (jm.2 : ℝ) * (3 * dist (c jm.1) z₀)⁻¹ ^ n}
  have hAc : ∀ jm, IsClosed (A jm) := fun jm => by
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le (T jm.1 n).continuous.norm continuous_const
  have hAU : ⋃ jm, A jm = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨ρ, hρ, G, hG, hGe⟩ := hext q
    obtain ⟨j, hj⟩ := (hc.eventually (ball_mem_nhds z₀ (by positivity : 0 < ρ / 4))).exists
    have h3δ : 0 < 3 * dist (c j) z₀ := by have := hδ j; positivity
    have hsub : closedBall (c j) (3 * dist (c j) z₀) ⊆ ball z₀ ρ := fun w hw => by
      rw [mem_closedBall] at hw; rw [mem_ball]
      linarith [dist_triangle w (c j) z₀]
    obtain ⟨M, hM⟩ := (isCompact_sphere (c j) (3 * dist (c j) z₀)).exists_bound_of_continuousOn
      (hG.mono (sphere_subset_closedBall.trans hsub)).continuousOn
    have heq : e q =ᶠ[𝓝 (c j)] G := by
      filter_upwards [(isOpen_ball.inter hZo).mem_nhds
        (⟨mem_ball.2 (by linarith), hcZ j⟩ : c j ∈ ball z₀ ρ ∩ Z)] with w hw
      exact (hGe w hw).symm
    refine mem_iUnion.2 ⟨(j, ⌈M⌉₊), fun n => ?_⟩
    calc ‖T j n q‖ = ‖cauchyPowerSeries G (c j) (3 * dist (c j) z₀) n (fun _ => 1)‖ := by
          simp only [T, coeffCLM_apply]
          rw [cauchyPowerSeries_eq_of_eventuallyEq (hr j) h3δ
            ((he.differentiableOn q).mono (hrZ j)) (hG.mono hsub) heq]
      _ ≤ M * (3 * dist (c j) z₀)⁻¹ ^ n := (norm_cauchyPowerSeries_apply_one_le _ _ _ _).trans
          (norm_cauchyPowerSeries_le_of_sphere h3δ hM n)
      _ ≤ ((⌈M⌉₊ : ℕ) : ℝ) * (3 * dist (c j) z₀)⁻¹ ^ n := by gcongr; exact Nat.le_ceil M
  have : Nonempty X := ⟨0⟩
  obtain ⟨⟨j, m⟩, q₀, hq₀⟩ := nonempty_interior_of_iUnion_of_closed hAc hAU
  obtain ⟨η, hη, hηA⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hq₀)
  have h3δ : 0 < 3 * dist (c j) z₀ := by have := hδ j; positivity
  have hT : ∀ q n, ‖T j n q‖ ≤ 4 * m / η * ‖q‖ * (3 * dist (c j) z₀)⁻¹ ^ n := by
    intro q n
    have hB : ∀ x, ‖x‖ < η → ‖T j n x‖ ≤ 2 * (m * (3 * dist (c j) z₀)⁻¹ ^ n) := by
      intro x hx
      have h1 : q₀ + x ∈ A (j, m) :=
        hηA (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hx)
      have h2 : q₀ ∈ A (j, m) := hηA (mem_ball_self hη)
      have h := norm_sub_le (T j n (q₀ + x)) (T j n q₀)
      have hsub : T j n (q₀ + x) - T j n q₀ = T j n x := by rw [map_add, add_sub_cancel_left]
      rw [hsub] at h
      linarith [h1 n, h2 n]
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hqpos : 0 < ‖q‖ := norm_pos_iff.2 hq
      have ht : 0 < η / (2 * ‖q‖) := by positivity
      have hx := hB (((η / (2 * ‖q‖) : ℝ) : ℂ) • q) (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        field_simp; linarith)
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hx
      calc ‖T j n q‖ = (η / (2 * ‖q‖))⁻¹ * (η / (2 * ‖q‖) * ‖T j n q‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        _ ≤ (η / (2 * ‖q‖))⁻¹ * (2 * (m * (3 * dist (c j) z₀)⁻¹ ^ n)) := by gcongr
        _ = 4 * m / η * ‖q‖ * (3 * dist (c j) z₀)⁻¹ ^ n := by rw [inv_div]; ring
  let Ψ : X → ℂ → ℂ := fun q w => (cauchyPowerSeries (e q) (c j) (r j)).sum (w - c j)
  have hΨ : ∀ q, DifferentiableOn ℂ (Ψ q) (ball (c j) (3 * dist (c j) z₀)) ∧
      Ψ q =ᶠ[𝓝 (c j)] e q ∧
      ∀ w ∈ ball (c j) (2 / 3 * (3 * dist (c j) z₀)), ‖Ψ q w‖ ≤ 3 * (4 * m / η * ‖q‖) :=
    fun q => exists_extension_of_coeff_bound (hr j) h3δ ((he.differentiableOn q).mono (hrZ j))
      fun n => hT q n
  have hball : ball z₀ (dist (c j) z₀) ⊆ ball (c j) (2 / 3 * (3 * dist (c j) z₀)) :=
    fun w hw => by
      rw [mem_ball] at hw ⊢
      have := dist_triangle w z₀ (c j)
      rw [dist_comm z₀ (c j)] at this
      linarith
  have hball' : ball (c j) (2 / 3 * (3 * dist (c j) z₀)) ⊆ ball (c j) (3 * dist (c j) z₀) :=
    ball_subset_ball (by linarith)
  have hanalytic : ∀ q, AnalyticOnNhd ℂ (Ψ q) (ball (c j) (3 * dist (c j) z₀)) := fun q =>
    (hΨ q).1.analyticOnNhd isOpen_ball
  have hcmem : c j ∈ ball (c j) (3 * dist (c j) z₀) := mem_ball_self h3δ
  have hZn : Z ∈ 𝓝 (c j) := hZo.mem_nhds (hcZ j)
  refine ⟨dist (c j) z₀, hδ j, Ψ, ⟨fun q₁ q₂ w hw => ?_, fun a q w hw => ?_,
    fun q => (hΨ q).1.mono (hball.trans hball')⟩,
    ⟨3 * (4 * m / η), fun q w hw => by have := (hΨ q).2.2 w (hball hw); linarith⟩,
    fun q w hw => ?_⟩
  · have h := (hanalytic (q₁ + q₂)).eqOn_of_preconnected_of_eventuallyEq
      ((hanalytic q₁).add (hanalytic q₂)) (convex_ball _ _).isPreconnected hcmem (by
        filter_upwards [(hΨ (q₁ + q₂)).2.1, (hΨ q₁).2.1, (hΨ q₂).2.1, hZn]
          with w h h1 h2 hw
        rw [h]; show e (q₁ + q₂) w = Ψ q₁ w + Ψ q₂ w; rw [h1, h2]; exact he.add q₁ q₂ w hw)
    exact h (hball' (hball hw))
  · have h := (hanalytic (a • q)).eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_const (v := a)).mul (hanalytic q)) (convex_ball _ _).isPreconnected hcmem (by
        filter_upwards [(hΨ (a • q)).2.1, (hΨ q).2.1, hZn] with w h h1 hw
        rw [h]; show e (a • q) w = a * Ψ q w; rw [h1]; exact he.smul a q w hw)
    exact h (hball' (hball hw))
  · have hU : IsOpen (ball (c j) (2 / 3 * (3 * dist (c j) z₀)) ∩ Z) := isOpen_ball.inter hZo
    have h := ((hanalytic q).mono (inter_subset_left.trans hball')).eqOn_of_preconnected_of_eventuallyEq
      (((he.differentiableOn q).mono inter_subset_right).analyticOnNhd hU) (hZconn _ _)
      ⟨mem_ball_self (by linarith), hcZ j⟩ (hΨ q).2.1
    exact h ⟨hball hw.1, hw.2⟩

/-- Through a point `s ≠ b`, at most one of the segments from `b` to `b + v (κ + t i)`, `t` real,
passes, when `v ≠ 0` and `κ ≠ 0` is real. -/
theorem eq_of_mem_segment_of_mem_segment {b v s : ℂ} {κ : ℝ} (hv : v ≠ 0) (hκ : κ ≠ 0)
    (hs : s ≠ b) {t₁ t₂ : ℝ} (h₁ : s ∈ segment ℝ b (b + v * (κ + t₁ * I)))
    (h₂ : s ∈ segment ℝ b (b + v * (κ + t₂ * I))) : t₁ = t₂ := by
  rw [segment_eq_image'] at h₁ h₂
  obtain ⟨θ₁, -, hθ₁⟩ := h₁
  obtain ⟨θ₂, -, hθ₂⟩ := h₂
  simp only [add_sub_cancel_left, Complex.real_smul] at hθ₁ hθ₂
  have h : v * ((θ₁ : ℂ) * (κ + t₁ * I)) = v * ((θ₂ : ℂ) * (κ + t₂ * I)) := by
    linear_combination hθ₁ - hθ₂
  have h' := mul_left_cancel₀ hv h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
  have hθ : θ₁ = θ₂ := by
    have : (θ₁ - θ₂) * κ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hκ
  have hθ0 : θ₁ ≠ 0 := by
    rintro rfl
    apply hs
    rw [← hθ₁]
    simp
  subst hθ
  have : θ₁ * (t₁ - t₂) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hθ0
  · linarith

/-- **A convex open set in `ℂ` stays preconnected after removing finitely many points.** Two of
its points `x ≠ y` are joined by the broken lines through `(x + y)/2 + t i (y - x)` for small
real `t`. Each removed point lies on at most two of them, so one avoids every removed point. -/
theorem isPreconnected_convex_diff_finite {U S : Set ℂ} (hU : Convex ℝ U) (hUo : IsOpen U)
    (hS : S.Finite) : IsPreconnected (U \ S) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨{x}, singleton_subset_iff.2 hx, rfl, rfl, isPreconnected_singleton⟩
  have hv : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  let p : ℝ → ℂ := fun t => x + (y - x) * ((1 / 2 : ℝ) + t * I)
  have hp' : ∀ t : ℝ, p t = y + (y - x) * ((-1 / 2 : ℝ) + t * I) := fun t => by
    simp only [p]; push_cast; ring
  have hm : p 0 ∈ U := by
    have : p 0 = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      simp only [p, Complex.real_smul]; push_cast; ring
    rw [this]; exact hU hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo (p 0) hm
  have hvpos : 0 < ‖y - x‖ := norm_pos_iff.2 hv
  have hpU : ∀ t : ℝ, t ∈ Ioo (-(ε / ‖y - x‖)) (ε / ‖y - x‖) → p t ∈ U := fun t ht => hεU (by
    rw [mem_ball, dist_eq_norm]
    have : p t - p 0 = (t : ℂ) * I * (y - x) := by simp only [p]; push_cast; ring
    rw [this, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
    have h := abs_lt.2 ht
    rwa [lt_div_iff₀ hvpos] at h)
  let B : Set ℝ := ⋃ s ∈ S, ({t | s ∈ segment ℝ x (p t)} ∪ {t | s ∈ segment ℝ y (p t)})
  have hB : B.Finite := by
    refine hS.biUnion fun s hs => Set.Finite.union (Set.Subsingleton.finite ?_)
      (Set.Subsingleton.finite ?_)
    · intro t₁ h₁ t₂ h₂
      exact eq_of_mem_segment_of_mem_segment (b := x) (κ := 1 / 2) hv (by norm_num)
        (fun h => hx.2 (by rw [← h]; exact hs)) h₁ h₂
    · intro t₁ h₁ t₂ h₂
      have h₁' : s ∈ segment ℝ y (y + (y - x) * ((-1 / 2 : ℝ) + t₁ * I)) := hp' t₁ ▸ h₁
      have h₂' : s ∈ segment ℝ y (y + (y - x) * ((-1 / 2 : ℝ) + t₂ * I)) := hp' t₂ ▸ h₂
      exact eq_of_mem_segment_of_mem_segment hv (by norm_num) (fun h => hy.2 (by rw [← h]; exact hs)) h₁' h₂'
  have hη : -(ε / ‖y - x‖) < ε / ‖y - x‖ := by
    have : 0 < ε / ‖y - x‖ := by positivity
    linarith
  obtain ⟨t, ht, htB⟩ := ((Set.Ioo_infinite hη).sdiff hB).nonempty
  have hptU := hpU t ht
  refine ⟨segment ℝ x (p t) ∪ segment ℝ (p t) y, ?_, Or.inl (left_mem_segment ℝ _ _),
    Or.inr (right_mem_segment ℝ _ _), (convex_segment _ _).isPreconnected.union (p t)
      (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected⟩
  rintro z (hz | hz)
  · refine ⟨hU.segment_subset hx.1 hptU hz, fun hzS => htB ?_⟩
    exact mem_biUnion hzS (Or.inl hz)
  · refine ⟨hU.segment_subset hptU hy.1 hz, fun hzS => htB ?_⟩
    exact mem_biUnion hzS (Or.inr (show z ∈ segment ℝ y (p t) by rw [segment_symm]; exact hz))

/-- **Differentiating along the diagonal.** If continuous linear functionals `L z` are bounded
uniformly near `z₀` and `w ↦ L w x` is differentiable at `z₀` for every `x`, then
`z ↦ L z (q z)` is differentiable at `z₀` whenever `q` is. -/
theorem hasDerivAt_clm_apply_of_bounded {L : ℂ → X →L[ℂ] ℂ} {q : ℂ → X} {z₀ : ℂ} {q' : X}
    {C : ℝ} (hL : ∀ᶠ z in 𝓝 z₀, ‖L z‖ ≤ C) (hLd : ∀ x, DifferentiableAt ℂ (fun w => L w x) z₀)
    (hq : HasDerivAt q q' z₀) :
    HasDerivAt (fun z => L z (q z)) (deriv (fun w => L w (q z₀)) z₀ + L z₀ q') z₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hA : (fun z => L z (q z₀) - L z₀ (q z₀) - (z - z₀) • deriv (fun w => L w (q z₀)) z₀)
      =o[𝓝 z₀] fun z => z - z₀ :=
    hasDerivAt_iff_isLittleO.1 (hLd (q z₀)).hasDerivAt
  have hB : (fun z => L z (q z - q z₀ - (z - z₀) • q')) =o[𝓝 z₀] fun z => z - z₀ := by
    refine IsBigO.trans_isLittleO ?_ (hasDerivAt_iff_isLittleO.1 hq)
    refine IsBigO.of_bound C ?_
    filter_upwards [hL] with z hz
    exact ((L z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hC : (fun z => (z - z₀) * (L z q' - L z₀ q')) =o[𝓝 z₀] fun z => z - z₀ := by
    have h1 : (fun z => L z q' - L z₀ q') =o[𝓝 z₀] fun _ => (1 : ℂ) :=
      (isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 (hLd q').continuousAt.tendsto)
    exact ((isBigO_refl (fun z => z - z₀) (𝓝 z₀)).mul_isLittleO h1).congr_right fun z => mul_one _
  refine ((hA.add hB).add hC).congr_left fun z => ?_
  simp only [map_sub, map_smul, smul_eq_mul]
  ring

/-- The differentiability form of `hasDerivAt_clm_apply_of_bounded`. -/
theorem differentiableAt_clm_apply_of_bounded {L : ℂ → X →L[ℂ] ℂ} {q : ℂ → X} {z₀ : ℂ}
    {C : ℝ} (hL : ∀ᶠ z in 𝓝 z₀, ‖L z‖ ≤ C) (hLd : ∀ x, DifferentiableAt ℂ (fun w => L w x) z₀)
    (hq : DifferentiableAt ℂ q z₀) : DifferentiableAt ℂ (fun z => L z (q z)) z₀ :=
  (hasDerivAt_clm_apply_of_bounded hL hLd hq.hasDerivAt).differentiableAt

end Langlands.Analysis.HolomorphicFamily
