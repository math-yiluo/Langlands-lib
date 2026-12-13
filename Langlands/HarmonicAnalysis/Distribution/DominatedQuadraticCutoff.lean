import Langlands.HarmonicAnalysis.Distribution.DominatedTestConvergence
import Langlands.HarmonicAnalysis.Distribution.QuadraticLevelRaising

/-! # Quadratic cutoff estimates from convergence on dominated tests -/

noncomputable section

open Filter Module MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {q : E → ℝ} {g : ℝ → ℝ}

variable [MeasurableSpace E] {μ : Measure E} {S : 𝓓'(Ω, ℂ)}

/-- A scaled test divided by its dilation parameter. For a profile equal to the
identity near zero and positive parameter, this agrees with `q * f` near the zero level. -/
def quadraticLevelCutoffTest (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (f : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) := (n : ℝ)⁻¹ • scaledLevelTest hq hg n f

theorem HasDominatedTestConvergence.tendsto_scaledLevelTest (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hi : HasDominatedTestConvergence μ S) (ha : ∀ᵐ x ∂μ, q x ≠ 0)
    (f : 𝓓(Ω, ℝ)) :
    Tendsto (fun n => S (scaledLevelTest hq hg n f)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
  apply hi f _ |C|
  · intro n x
    have hbound : ‖g (n * q x)‖ ≤ |C| := by
      by_cases hx : (n : ℝ) * q x ∈ tsupport g
      · exact (hC _ hx).trans (le_abs_self _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact abs_nonneg _
    rw [scaledLevelTest_apply, mul_comm (f x), norm_mul]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  · filter_upwards [ha] with x hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (R / ‖q x‖))] with n hn
    have h : (n : ℝ) * q x ∉ tsupport g := by
      intro hm
      have hh : ‖(n : ℝ) * q x‖ ≤ R := hR _ hm
      rw [norm_mul, Real.norm_natCast] at hh
      exact (not_lt_of_ge hh) ((div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hn)
    simp [scaledLevelTest_apply, image_eq_zero_of_notMem_tsupport h]

private theorem cutoff_derivatives (hg : ContDiff ℝ ∞ g) (a : ℝ) (ha : a ≠ 0) :
    let θ := fun t => a⁻¹ * g (a * t)
    deriv θ = (fun t => deriv g (a * t)) ∧
      ∀ t, deriv (deriv θ) t = deriv (deriv g) (a * t) * a := by
  intro θ
  have hd {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (t : ℝ) :
      HasDerivAt (fun s => w (a * s)) (deriv w (a * t) * a) t := by
    simpa using! ((hw.differentiable (by simp) (a * t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul a))
  have he : deriv θ = (fun t => deriv g (a * t)) := by
    funext t
    rw [show deriv θ t = _ from ((hd hg t).const_mul a⁻¹).deriv]
    field_simp
  refine ⟨he, ?_⟩
  rw [he]
  exact fun t => (hd (contDiff_infty_iff_deriv.mp hg).2 t).deriv

variable (B : LinearMap.BilinForm ℝ E) (P : E →L[ℝ] E)
  (hP : ∀ x y, B (P x) y = B (P y) x) (hPP : ∀ x, P (P x) = P x)
  (hB : B.Nondegenerate) (hs : B.IsSymm) (b : Basis ι ℝ E)

local notation "Q" => projectedQuadraticLevel B P
local notation "hQ" => contDiff_projectedQuadraticLevel B P
local notation "L" => bilinFormLaplacianTestCLM (Ω := Ω) B hB b

set_option maxHeartbeats 600000 in
include hP hPP hs in
theorem HasDominatedTestConvergence.tendsto_laplacian_scaledLevelTest (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hi : HasDominatedTestConvergence μ S) (ha : ∀ᵐ x ∂μ, Q x ≠ 0) (f : 𝓓(Ω, ℝ)) :
    Tendsto (fun n : ℕ => S (L (quadraticLevelCutoffTest hQ hg n f))) atTop (𝓝 0) := by
  have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have he : ContDiff ℝ ∞ (fun t => t * deriv (deriv g) t) :=
    contDiff_id.mul (contDiff_infty_iff_deriv.mp hd).2
  have hk : HasCompactSupport (fun t => t * deriv (deriv g) t) :=
    HasCompactSupport.mul_left (f := id) hc.deriv.deriv
  let u := (4 : ℝ) • smoothRealVectorFieldTestCLM P.contDiff.contDiffOn f +
    (2 * LinearMap.trace ℝ E P.toLinearMap) • f
  have h₀ := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul
    (HasDominatedTestConvergence.tendsto_scaledLevelTest hQ hg hc hi ha (L f))
  have h₁ := HasDominatedTestConvergence.tendsto_scaledLevelTest hQ hd hc.deriv hi ha u
  have h₂ := HasDominatedTestConvergence.tendsto_scaledLevelTest hQ he hk hi ha ((4 : ℝ) • f)
  have h := (h₀.add h₁).add h₂
  simp only [smul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let θ := fun t => (n : ℝ)⁻¹ * g (n * t)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  have htest : (n : ℝ)⁻¹ • scaledLevelTest hQ hg n f =
      localScalarMultiplierCLM (hθ.comp hQ).contDiffOn f := by
    ext x
    simp only [smul_apply, smul_eq_mul, scaledLevelTest_apply, localScalarMultiplierCLM_apply,
      Function.comp_apply, θ]
    ring
  have htest' : L ((n : ℝ)⁻¹ • scaledLevelTest hQ hg n f) =
      (n : ℝ)⁻¹ • scaledLevelTest hQ hg n (L f) + scaledLevelTest hQ hd n u +
      scaledLevelTest hQ he n ((4 : ℝ) • f) := by
    rw [htest]
    ext x
    rw [bilinFormLaplacianTestCLM_projectedQuadraticLevel B P hP hPP hB hs b hθ f x]
    obtain ⟨h₁', h₂'⟩ := cutoff_derivatives hg _ hn'
    rw [h₂', h₁']
    simp only [u, θ, add_apply, smul_apply, smul_eq_mul, scaledLevelTest_apply,
      smoothRealVectorFieldTestCLM_apply]
    ring
  rw [quadraticLevelCutoffTest, htest', map_add, map_add, map_smul]
  rfl

include hP hPP hs in
/-- The eigen-equation away from the zero level extends to all tests after
multiplying the defect by the quadratic level. -/
theorem HasDominatedTestConvergence.mul_defect_eq_zero (hi : HasDominatedTestConvergence μ S)
    (ha : ∀ᵐ x ∂μ, Q x ≠ 0) (z : ℂ)
    (hvan : Distribution.IsVanishingOn
      (bilinFormLaplacianDistributionAction B hB b S - z • S) {x | Q x ≠ 0})
    (f : 𝓓(Ω, ℝ)) :
    (bilinFormLaplacianDistributionAction B hB b S - z • S)
      (localScalarMultiplierCLM (hQ).contDiffOn f) = 0 := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let w := fun t => t * ψ t
  have hw : ContDiff ℝ ∞ w := contDiff_id.mul ψ.contDiff
  have hc : HasCompactSupport w := HasCompactSupport.mul_left (f := id) ψ.hasCompactSupport
  let F (n : ℕ) := quadraticLevelCutoffTest hQ hw n f
  let D := bilinFormLaplacianDistributionAction B hB b S - z • S
  have hlim : Tendsto (fun n => D (F n)) atTop (𝓝 0) := by
    have hl := HasDominatedTestConvergence.tendsto_laplacian_scaledLevelTest B P hP hPP hB hs b hw hc hi ha f
    have h₀ := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul
      (HasDominatedTestConvergence.tendsto_scaledLevelTest hQ hw hc hi ha f)
    have ht := hl.sub (h₀.const_smul z)
    simp only [smul_zero, sub_zero] at ht
    apply ht.congr'
    filter_upwards with n
    change _ = S (L (F n)) - z • S ((n : ℝ)⁻¹ • scaledLevelTest hQ hw n f)
    rw [map_smul S]
    rfl
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hvan
  intro x hx hx₀
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  have ht : Tendsto (fun y => (n : ℝ) * Q y) (𝓝 x) (𝓝 0) := by
    simpa only [Pi.mul_apply, hx₀, mul_zero] using!
      ((continuous_const (y := (n : ℝ))).mul (hQ).continuous).tendsto x
  filter_upwards [ht.eventually ψ.eventuallyEq_one] with y hy
  change ψ ((n : ℝ) * Q y) = 1 at hy
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [sub_apply, F, quadraticLevelCutoffTest, localScalarMultiplierCLM_apply, smul_apply, smul_eq_mul,
    scaledLevelTest_apply, w, hy, Pi.zero_apply]
  field_simp
  ring

include hP hPP hs in
theorem HasDominatedTestConvergence.raising_defect_eq_zero (hi : HasDominatedTestConvergence μ S)
    (ha : ∀ᵐ x ∂μ, Q x ≠ 0) (z : ℂ) :
    let D := bilinFormLaplacianDistributionAction B hB b S - z • S
    Distribution.IsVanishingOn D {x | Q x ≠ 0} → quadraticLevelRaising B P D = 0 := by
  intro D hvan
  apply DFunLike.ext
  intro f
  change D ((-1 / 4 : ℝ) • localScalarMultiplierCLM (hQ).contDiffOn f) = 0
  rw [map_smul, hi.mul_defect_eq_zero B P hP hPP hB hs b ha z hvan f, smul_zero]

end Langlands.HarmonicAnalysis
