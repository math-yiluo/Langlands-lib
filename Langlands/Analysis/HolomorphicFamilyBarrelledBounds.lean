import Langlands.Analysis.HolomorphicFamilyUniformBounds
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Local seminorm bounds for holomorphic families

The Cauchy estimates propagate uniform bounds for a pointwise holomorphic family
of linear functionals on a barrelled space. On an open convex parameter domain,
one can start with continuity of the functionals on any nonempty open subset.
-/

noncomputable section

open Complex Metric Set Filter Topology
open scoped NNReal

set_option autoImplicit false

namespace Langlands.Analysis.HolomorphicFamily

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- In a neighborhood of `z`, one continuous seminorm bounds every evaluation. -/
def HasLocalSeminormBound {P : Type*} [PseudoMetricSpace P]
    (L : P → X →ₗ[ℂ] ℂ) (z : P) : Prop :=
  ∃ ε > 0, ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ w ∈ ball z ε, ∀ x, ‖L w x‖ ≤ p x

private theorem exists_continuous_seminorm_sup [BarrelledSpace ℂ X] {ι : Type*}
    (p : ι → Seminorm ℂ X) (hcont : ∀ i, Continuous (p i))
    (hbounded : ∀ x, ∃ M, ∀ i, p i x ≤ M) :
    ∃ q : Seminorm ℂ X, Continuous q ∧ ∀ i, p i ≤ q := by
  have hbdd : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr fun x => by
    obtain ⟨M, hM⟩ := hbounded x
    exact ⟨M, forall_mem_range.mpr hM⟩
  refine ⟨⨆ i, p i, ?_, fun i => le_ciSup hbdd i⟩
  rw [Seminorm.coe_iSup_eq hbdd]
  exact Seminorm.continuous_iSup p hcont hbdd

/-- Continuous linear functionals with continuous scalar evaluations on a compact
parameter set admit a common continuous seminorm bound on that set. -/
theorem exists_continuous_seminorm_bound_of_isCompact [BarrelledSpace ℂ X]
    {P : Type*} [TopologicalSpace P] {K : Set P} {L : P → X →ₗ[ℂ] ℂ}
    (hK : IsCompact K) (hL : ∀ w ∈ K, Continuous (L w))
    (hcont : ∀ x, ContinuousOn (fun w => L w x) K) :
    ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ w ∈ K, ∀ x, ‖L w x‖ ≤ p x := by
  let q : K → Seminorm ℂ X := fun w => (normSeminorm ℂ ℂ).comp (L w)
  obtain ⟨p, hp, hqp⟩ := exists_continuous_seminorm_sup q
    (fun w => (hL w w.2).norm) fun x => by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont x)
      exact ⟨M, fun w => hM w w.2⟩
  exact ⟨p, hp, fun w hw x => hqp ⟨w, hw⟩ x⟩

private theorem continuous_of_seminorm_bound [IsTopologicalAddGroup X] {L : X →ₗ[ℂ] ℂ}
    {p : Seminorm ℂ X} (hp : Continuous p) (hL : ∀ x, ‖L x‖ ≤ p x) : Continuous L := by
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h := hp.continuousAt (x := (0 : X))
  rw [ContinuousAt, map_zero] at h
  exact squeeze_zero (fun x => norm_nonneg (L x)) hL h

private def cauchyCoeff (L : ℂ → X →ₗ[ℂ] ℂ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x, DifferentiableOn ℂ (fun w => L w x) (closedBall c r)) (n : ℕ) :
    X →ₗ[ℂ] ℂ where
  toFun x := cauchyPowerSeries (fun w => L w x) c r n (fun _ => 1)
  map_add' x y := by
    have hxy : (fun w => L w (x + y)) = (fun w => L w x) + (fun w => L w y) :=
      funext fun w => map_add (L w) x y
    have h := (hasFPowerSeriesOnBall_cauchyPowerSeries hr (hd (x + y))).hasFPowerSeriesAt
    rw [h.eq_formalMultilinearSeries
      (((hasFPowerSeriesOnBall_cauchyPowerSeries hr (hd x)).add
        (hasFPowerSeriesOnBall_cauchyPowerSeries hr (hd y))).hasFPowerSeriesAt.congr
          (Filter.Eventually.of_forall (congrFun hxy.symm)))]
    rfl
  map_smul' a x := by
    have hax : (fun w => L w (a • x)) = (fun w => a • L w x) :=
      funext fun w => map_smul (L w) a x
    have h := (hasFPowerSeriesOnBall_cauchyPowerSeries hr (hd (a • x))).hasFPowerSeriesAt
    have h' := (hasFPowerSeriesOnBall_cauchyPowerSeries hr (hd x)).const_smul (c := a)
    rw [h.eq_formalMultilinearSeries
      (h'.hasFPowerSeriesAt.congr (Filter.Eventually.of_forall (congrFun hax.symm)))]
    rfl

variable [IsTopologicalAddGroup X] [BarrelledSpace ℂ X]

private theorem hasLocalSeminormBound_of_mem_closure {L : ℂ → X →ₗ[ℂ] ℂ} {Z : Set ℂ}
    (hZ : IsOpen Z) (hhol : ∀ x, DifferentiableOn ℂ (fun w => L w x) Z) {z : ℂ}
    (hz : z ∈ Z) (hcl : z ∈ closure {w | HasLocalSeminormBound L w}) :
    HasLocalSeminormBound L z := by
  obtain ⟨ρ, hρ, hρZ⟩ := Metric.isOpen_iff.mp hZ z hz
  set R := ρ / 4
  have hR : 0 < R := by positivity
  obtain ⟨c, hc, hcz⟩ := Metric.mem_closure_iff.mp hcl (R / 2) (by positivity)
  obtain ⟨ε, hε, p, hp, hpL⟩ := hc
  set r := min (ε / 2) R
  have hr : 0 < r := lt_min (by positivity) hR
  have hRZ : closedBall c R ⊆ Z := fun w hw => hρZ (by
    rw [mem_ball]
    rw [mem_closedBall] at hw
    have hcz' : dist c z < R / 2 := by simpa only [dist_comm c z] using hcz
    linarith [show R = ρ / 4 from rfl, dist_triangle w c z])
  have hrZ : closedBall c r ⊆ Z :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans hRZ
  have hdR (x : X) := (hhol x).mono hRZ
  have hdr (x : X) := (hhol x).mono hrZ
  have hsph : sphere c r ⊆ ball c ε := by
    intro w hw
    rw [mem_ball, mem_sphere.mp hw]
    have := min_le_left (ε / 2) R
    linarith
  let a := cauchyCoeff L hr hdr
  have ha (x : X) (n : ℕ) :
      a n x = cauchyPowerSeries (fun w => L w x) c R n (fun _ => 1) := by
    change cauchyPowerSeries (fun w => L w x) c r n (fun _ => 1) = _
    rw [cauchyPowerSeries_eq_of_eventuallyEq hr hR (hdr x) (hdR x) EventuallyEq.rfl]
  let q (n : ℕ) : Seminorm ℂ X := (R ^ n).toNNReal • (normSeminorm ℂ ℂ).comp (a n)
  have hq_apply (n : ℕ) (x : X) : q n x = R ^ n * ‖a n x‖ := by
    simp [q, smul_apply, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hR.le _)]
  have hqcont (n : ℕ) : Continuous (q n) := by
    let C : ℝ≥0 := (R ^ n * r⁻¹ ^ n).toNNReal
    have hC : (C : ℝ) = R ^ n * r⁻¹ ^ n := Real.coe_toNNReal _ (by positivity)
    refine Seminorm.continuous_of_le (q := C • p)
      (hp.const_mul (C : ℝ)) fun x => ?_
    have h := (norm_cauchyPowerSeries_apply_one_le (fun w => L w x) c r n).trans
      (norm_cauchyPowerSeries_le_of_sphere hr (fun w hw => hpL w (hsph hw) x) n)
    calc
      q n x = R ^ n * ‖a n x‖ := hq_apply n x
      _ ≤ R ^ n * (p x * r⁻¹ ^ n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (C • p) x := by rw [smul_apply, NNReal.smul_def, hC]; ring
  obtain ⟨s, hs, hqs⟩ := exists_continuous_seminorm_sup q hqcont fun x => by
    obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
      ((hdR x).mono sphere_subset_closedBall).continuousOn
    refine ⟨M, fun n => ?_⟩
    have h := (norm_cauchyPowerSeries_apply_one_le (fun w => L w x) c R n).trans
      (norm_cauchyPowerSeries_le_of_sphere hR hM n)
    calc
      q n x = R ^ n * ‖cauchyPowerSeries (fun w => L w x) c R n (fun _ => 1)‖ := by
        rw [hq_apply, ha]
      _ ≤ R ^ n * (M * R⁻¹ ^ n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = M := by rw [inv_pow]; field_simp
  have hcoef (x : X) (n : ℕ) :
      ‖cauchyPowerSeries (fun w => L w x) c R n (fun _ => 1)‖ ≤ s x * R⁻¹ ^ n := by
    have h := hqs n x
    rw [hq_apply, ha] at h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  refine ⟨R / 2 - dist z c, sub_pos.mpr hcz, (3 : ℝ≥0) • s,
    hs.const_mul (3 : ℝ), fun w hw x => ?_⟩
  have hwc : dist w c < R / 2 := by
    have hwz := mem_ball.mp hw
    linarith [dist_triangle w z c]
  have hsmall : w ∈ ball c (2 / 3 * R) := mem_ball.mpr (by linarith)
  have hy : w - c ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    rw [Metric.eball_ofReal, mem_ball, dist_zero_right, ← dist_eq_norm]
    linarith
  have heq := (hasFPowerSeriesOnBall_cauchyPowerSeries hR (hdR x)).sum hy
  rw [show c + (w - c) = w by ring] at heq
  rw [heq, smul_apply, NNReal.smul_def, NNReal.coe_ofNat]
  exact (exists_extension_of_coeff_bound hR hR (hdR x) (hcoef x)).2.2 w hsmall

/-- A local continuous seminorm bound propagates on an open preconnected domain. -/
theorem hasLocalSeminormBound_of_isPreconnected {L : ℂ → X →ₗ[ℂ] ℂ} {Z : Set ℂ}
    (hZ : IsOpen Z) (hconn : IsPreconnected Z)
    (hhol : ∀ x, DifferentiableOn ℂ (fun w => L w x) Z) {z₀ : ℂ} (hz₀ : z₀ ∈ Z)
    (h₀ : HasLocalSeminormBound L z₀) : ∀ z ∈ Z, HasLocalSeminormBound L z :=
  hconn.subset_of_closure_inter_subset
    (Metric.isOpen_iff.mpr fun z ⟨ε, hε, p, hp, hL⟩ =>
      ⟨ε, hε, fun w hw => by
        rw [mem_ball] at hw
        refine ⟨ε - dist w z, sub_pos.mpr hw, p, hp, fun v hv x => hL v ?_ x⟩
        rw [mem_ball] at hv ⊢
        linarith [dist_triangle v w z]⟩)
    ⟨z₀, hz₀, h₀⟩ fun z hz => hasLocalSeminormBound_of_mem_closure hZ hhol hz.2 hz.1

/-- On an open real-convex domain in a complex normed space, continuity of the
functionals propagates along complex lines. -/
theorem continuous_eval_of_convex {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {L : P → X →ₗ[ℂ] ℂ} {U Z : Set P} (hZ : IsOpen Z) (hconv : Convex ℝ Z)
    (hhol : ∀ x, DifferentiableOn ℂ (fun w => L w x) Z) (hU : IsOpen U) (hUZ : U ⊆ Z)
    (hUne : U.Nonempty) (hinit : ∀ w ∈ U, Continuous (L w)) :
    ∀ w ∈ Z, Continuous (L w) := by
  obtain ⟨z₀, hz₀⟩ := hUne
  intro z hz
  let line : ℂ → P := fun t => t • (z - z₀) + z₀
  have hline : Differentiable ℂ line := (differentiable_id.smul_const (z - z₀)).add_const z₀
  have hline₀ : line 0 = z₀ := by simp [line]
  have hline₁ : line 1 = z := by simp [line]
  let Z' := line ⁻¹' Z
  have hZ' : IsOpen Z' := hZ.preimage hline.continuous
  have hconv' : Convex ℝ Z' := by
    let m : ℂ →ₗ[ℝ] P := ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (z - z₀)).restrictScalars ℝ
    exact (hconv.translate_preimage_left z₀).linear_preimage m
  let L' (w : ℂ) := L (line w)
  have hhol' (x : X) : DifferentiableOn ℂ (fun w => L' w x) Z' :=
    (hhol x).comp hline.differentiableOn (mapsTo_preimage line Z)
  have hmem : (0 : ℂ) ∈ line ⁻¹' U := by
    rw [mem_preimage, hline₀]
    exact hz₀
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hU.preimage hline.continuous).mem_nhds hmem)
  have hεZ : closedBall (0 : ℂ) ε ⊆ Z' := hεU.trans (preimage_mono hUZ)
  obtain ⟨p, hp, hpL⟩ := exists_continuous_seminorm_bound_of_isCompact
    (isCompact_closedBall (0 : ℂ) ε) (L := L') (fun w hw => hinit (line w) (hεU hw))
    (fun x => ((hhol' x).mono hεZ).continuousOn)
  have h₀ : HasLocalSeminormBound L' 0 :=
    ⟨ε, hε, p, hp, fun w hw => hpL w (ball_subset_closedBall hw)⟩
  have h₁ : (1 : ℂ) ∈ Z' := by
    change line 1 ∈ Z
    rwa [hline₁]
  obtain ⟨δ, hδ, q, hq, hqL⟩ :=
    hasLocalSeminormBound_of_isPreconnected hZ' hconv'.isPreconnected hhol'
      (hUZ hmem) h₀ 1 h₁
  apply continuous_of_seminorm_bound hq
  simpa only [L', hline₁] using hqL 1 (mem_ball_self hδ)

/-- In a proper complex normed parameter space, continuity on a nonempty open
subset of an open real-convex domain gives a local common seminorm bound at
every point of the domain. -/
theorem hasLocalSeminormBound_of_convex {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [ProperSpace P]
    {L : P → X →ₗ[ℂ] ℂ} {U Z : Set P} (hZ : IsOpen Z) (hconv : Convex ℝ Z)
    (hhol : ∀ x, DifferentiableOn ℂ (fun w => L w x) Z) (hU : IsOpen U) (hUZ : U ⊆ Z)
    (hUne : U.Nonempty) (hinit : ∀ w ∈ U, Continuous (L w)) :
    ∀ w ∈ Z, HasLocalSeminormBound L w := by
  have hcont := continuous_eval_of_convex hZ hconv hhol hU hUZ hUne hinit
  intro w hw
  obtain ⟨ε, hε, hεZ⟩ := nhds_basis_closedBall.mem_iff.mp (hZ.mem_nhds hw)
  obtain ⟨p, hp, hpL⟩ := exists_continuous_seminorm_bound_of_isCompact
    (isCompact_closedBall w ε) (fun v hv => hcont v (hεZ hv))
    (fun x => ((hhol x).mono hεZ).continuousOn)
  exact ⟨ε, hε, p, hp, fun v hv => hpL v (ball_subset_closedBall hv)⟩

omit [BarrelledSpace ℂ X] in
/-- A local seminorm bound allows a continuous vector to vary with the parameter
in a continuous evaluation of the family. -/
theorem HasLocalSeminormBound.continuousWithinAt_apply {P : Type*} [PseudoMetricSpace P]
    {L : P → X →ₗ[ℂ] ℂ} {v : P → X} {Z : Set P} {z : P}
    (hL : HasLocalSeminormBound L z) (hv : ContinuousWithinAt v Z z)
    (hfixed : ContinuousWithinAt (fun w => L w (v z)) Z z) :
    ContinuousWithinAt (fun w => L w (v w)) Z z := by
  obtain ⟨ε, hε, p, hp, hpL⟩ := hL
  have hv₀ := hv.sub (continuousWithinAt_const (b := v z))
  have hnorm := hp.continuousAt.comp_continuousWithinAt hv₀
  have hlim : Tendsto (fun w => p (v w - v z)) (𝓝[Z] z) (𝓝 0) := by
    simpa [ContinuousWithinAt, Function.comp_def] using hnorm
  have hpval : Tendsto (fun w => L w (v w - v z)) (𝓝[Z] z) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hε)] with w hw
    exact hpL w hw _
  simpa only [ContinuousWithinAt, map_sub, sub_add_cancel, zero_add] using hpval.add hfixed

end Langlands.Analysis.HolomorphicFamily
