import Langlands.HarmonicAnalysis.Distribution.RankOneWallUniqueness
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Removal of the rank-one wall for locally integrable densities -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Langlands.HarmonicAnalysis

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Opens Z} {V : Opens ℝ}

local notation "W" => productTestDomain U V
local notation "Tests" => 𝓓(W, ℝ)
local notation "dQ" => TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) ((0 : Z), (1 : ℝ))
local notation "N" => normalCoordinatePowerTest
local notation "R" => rankOneRadialTransposeTest

/-- Multiplication by a dilated smooth function of the normal variable. -/
def rankOneNormalMultiplier {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    Tests →L[ℝ] Tests :=
  localScalarMultiplierCLM (hχ.comp (contDiff_const.mul contDiff_snd :
    ContDiff ℝ ∞ (fun x : Z × ℝ => t * x.2))).contDiffOn

local notation "M" => rankOneNormalMultiplier

@[simp]
theorem rankOneNormalMultiplier_apply {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ)
    (f : Tests) (x : Z × ℝ) : M hχ t f x = f x * χ (t * x.2) := rfl

private def firstProfile (χ : ℝ → ℝ) (s : ℝ) : ℝ := 8 * s * deriv χ s
private def secondProfile (χ : ℝ → ℝ) (s : ℝ) : ℝ :=
  4 * s ^ 2 * deriv (deriv χ) s + 2 * s * deriv χ s

private theorem smoothFirst {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (firstProfile χ) :=
  (contDiff_const.mul contDiff_id).mul ((contDiff_infty_iff_deriv.mp hχ).2)

private theorem smoothSecond {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (secondProfile χ) := by
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  exact ((contDiff_const.mul (contDiff_id.pow 2)).mul ((contDiff_infty_iff_deriv.mp hd).2)).add
    ((contDiff_const.mul contDiff_id).mul hd)

private theorem cutoff_rule {χ g : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ 2 g)
    (q t b : ℝ) (hb : g q = b * q) :
    let L (f : ℝ → ℝ) := 4 * q * deriv (deriv f) q + 2 * deriv f q
    L (fun x => g x * χ (t * x)) = L g * χ (t * q) +
      deriv g q * firstProfile χ (t * q) + b * secondProfile χ (t * q) := by
  intro L
  have hlin (x : ℝ) : HasDerivAt (fun y => t * y) t x := by
    simpa using (hasDerivAt_id' x).const_mul t
  have hd (x : ℝ) : HasDerivAt (fun y => χ (t * y)) (deriv χ (t * x) * t) x :=
    ((hχ.differentiable (by simp) _).hasDerivAt.comp x (hlin x))
  have hd' : HasDerivAt (fun y => deriv χ (t * y) * t) (deriv (deriv χ) (t * q) * t * t) q :=
    (((hχ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).differentiable_deriv_two _).hasDerivAt.comp q
      (hlin q)).mul_const t
  have h₁ : deriv (fun x => g x * χ (t * x)) =
      fun x => deriv g x * χ (t * x) + g x * (deriv χ (t * x) * t) := by
    funext x
    exact ((hg.differentiable (by norm_num) x).hasDerivAt.mul (hd x)).deriv
  have h₂ := (((hg.differentiable_deriv_two q).hasDerivAt.mul (hd q)).add
    ((hg.differentiable (by norm_num) q).hasDerivAt.mul hd')).deriv
  dsimp only [L, firstProfile, secondProfile]
  rw [h₁]
  erw [h₂]
  simp only [hb]
  ring

private theorem cutoff_transpose {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (f : Tests) :
    R (M hχ t (N 1 f)) = M hχ t (R (N 1 f)) + M (smoothFirst hχ) t (dQ (N 1 f)) +
      M (smoothSecond hχ) t f := by
  ext ⟨z, q⟩
  have hg : ContDiff ℝ 2 (fun s => N 1 f (z,s)) :=
    ((N 1 f).contDiff.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  simp only [add_apply, rankOneNormalMultiplier_apply, rankOneRadialTransposeTest_apply,
    lineDerivCLM_apply_normalSection]
  exact cutoff_rule hχ hg q t (f (z,q)) (by simp)

private theorem cutoff_off_wall {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : χ =ᶠ[𝓝 0] 1)
    (t : ℝ) (f : Tests) : tsupport (f - M hχ t f : Tests) ⊆ {x : Z × ℝ | x.2 ≠ 0} := by
  intro x hx hx0
  have ht : Tendsto (fun y : Z × ℝ => t * y.2) (𝓝 x) (𝓝 0) := by
    simpa [hx0] using! (continuous_const.mul continuous_snd : Continuous
      (fun y : Z × ℝ => t * y.2)).tendsto x
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  filter_upwards [ht.eventually h1] with y hy
  rw [sub_apply, rankOneNormalMultiplier_apply, show χ (t * y.2) = 1 from hy, mul_one, sub_self]
  rfl

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure (Z × ℝ)} {θ : Z × ℝ → ℂ}

private theorem cutoff_limit (hμ : ∀ᵐ x ∂μ, x.2 ≠ 0) (hθ : LocallyIntegrableOn θ W μ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) (g : Tests) :
    Tendsto (fun n : ℕ => Distribution.ofFun W θ μ ⊤ (M hχ (n : ℝ) g)) atTop (𝓝 0) := by
  simp_rw [Distribution.ofFun_apply hθ]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hχ.continuous
  have hi := g.integrable_smul hθ
  rw [← integral_zero (μ := μ) (G := ℂ)]
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖g x • θ x‖)
    (fun n => ((M hχ n g).integrable_smul hθ).aestronglyMeasurable) (hi.norm.const_mul C) ?_ ?_
  · intro n
    filter_upwards with x
    rw [rankOneNormalMultiplier_apply, mul_comm, mul_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  filter_upwards [hμ] with x hx
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * ‖x.2‖) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [hlim.eventually (eventually_gt_atTop r)] with n hn
  have hnot : (n : ℝ) * x.2 ∉ tsupport χ := fun h => (not_le.mpr hn) (by
    simpa [Metric.mem_closedBall, norm_mul] using hr h)
  rw [rankOneNormalMultiplier_apply, image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_smul]

private theorem cutoff_radial_limit (hμ : ∀ᵐ x ∂μ, x.2 ≠ 0) (hθ : LocallyIntegrableOn θ W μ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) (f : Tests) :
    Tendsto (fun n : ℕ => Distribution.ofFun W θ μ ⊤ (R (M hχ (n : ℝ) (N 1 f))))
      atTop (𝓝 0) := by
  have h₁ : HasCompactSupport (firstProfile χ) :=
    HasCompactSupport.mul_left (f := fun s => 8 * s) hK.deriv
  have h₂ : HasCompactSupport (secondProfile χ) :=
    (HasCompactSupport.mul_left (f := fun s => 4 * s ^ 2) hK.deriv.deriv).add
      (HasCompactSupport.mul_left (f := fun s => 2 * s) hK.deriv)
  simp_rw [cutoff_transpose, map_add]
  simpa only [add_zero] using (((cutoff_limit hμ hθ hχ hK (R (N 1 f))).add
    (cutoff_limit hμ hθ (smoothFirst hχ) h₁ (dQ (N 1 f)))).add
      (cutoff_limit hμ hθ (smoothSecond hχ) h₂ f))

/-- A locally integrable density on the entire box which gives an eigen-distribution
away from the wall represents it everywhere, provided the reference measure gives
the wall zero mass and the tangential operator commutes with normal multipliers. -/
theorem eq_ofFun_of_rankOneWallEigen {B : Tests →L[ℝ] Tests}
    (hB : IsRankOneTangentialTestOperator B)
    (hM : ∀ {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (f : Tests),
      B (M hχ t f) = M hχ t (B f))
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(W, ℂ))
    (hμ : ∀ᵐ x ∂μ, x.2 ≠ 0) (hθ : LocallyIntegrableOn θ W μ)
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} →
      S f = Distribution.ofFun W θ μ ⊤ f)
    (hS : ∀ f : Tests, S (k • R f + B f) = ev * S f) :
    S = Distribution.ofFun W θ μ ⊤ := by
  apply eq_of_rankOneWallEigen hB hk ev S _ hs hS
  intro f
  let T : 𝓓'(W, ℂ) := Distribution.ofFun W θ μ ⊤
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  let g := N 1 f
  let u (n : ℕ) := g - M hb n g
  have he (n : ℕ) : k • T (R (u n)) + T (B (u n)) = ev * T (u n) := by
    have hu := cutoff_off_wall hb b.eventuallyEq_one n g
    have hn := hS (u n)
    rw [map_add, map_smul, hs _ ((tsupport_rankOneRadialTransposeTest _).trans hu),
      hs _ ((hB.1 _).trans hu), hs _ hu] at hn
    exact hn
  have ht (v : Tests) : Tendsto (fun n : ℕ => T (v - M hb n v)) atTop (𝓝 (T v)) := by
    simp_rw [map_sub]
    simpa only [sub_zero] using (tendsto_const_nhds (x := T v)).sub
      (cutoff_limit hμ hθ hb b.hasCompactSupport v)
  have hr : Tendsto (fun n : ℕ => T (R (u n))) atTop (𝓝 (T (R g))) := by
    simp only [u, map_sub]
    simpa only [sub_zero] using (tendsto_const_nhds (x := T (R g))).sub
      (cutoff_radial_limit hμ hθ hb b.hasCompactSupport f)
  have hz : Tendsto (fun n : ℕ => T (B (u n))) atTop (𝓝 (T (B g))) := by
    simp only [u, B.map_sub, hM]
    exact ht (B g)
  rw [map_add, map_smul]
  exact tendsto_nhds_unique_of_eventuallyEq ((hr.const_smul k).add hz)
    ((ht g).const_mul ev) (Eventually.of_forall he)

end Langlands.HarmonicAnalysis
