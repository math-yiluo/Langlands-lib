import Langlands.Global.HermitianTubeVolume
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Reading transverse size from an injective differential -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Filter Asymptotics Topology
namespace Langlands.Global.WeilSiegel

variable {E B F H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace P]

private theorem variable_linear_estimate {f : E → B} {D : E →L[ℝ] B} (p₀ : P)
    (L : P → B →L[ℝ] E) (hL : Continuous L) (he : ∀ z, L p₀ (D z) = z)
    (h₀ : f 0 = 0) (hf : HasFDerivAt f D 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 ((0:E),p₀), |‖L z.2 (f z.1)‖ - ‖z.1‖| ≤ δ * ‖z.1‖ := by
  let C := ‖L p₀‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have hb : ∀ᶠ p in 𝓝 p₀, ‖L p‖ < C := hL.norm.continuousAt.eventually
    (gt_mem_nhds (lt_add_one _))
  have hd : Continuous fun p => (L p).comp D - ContinuousLinearMap.id ℝ E := by fun_prop
  have hd₀ : (L p₀).comp D - ContinuousLinearMap.id ℝ E = 0 := sub_eq_zero.mpr
    (ContinuousLinearMap.ext he)
  have ht : ∀ᶠ p in 𝓝 p₀, ‖(L p).comp D - ContinuousLinearMap.id ℝ E‖ < δ / 2 :=
    hd.norm.continuousAt.eventually (gt_mem_nhds (by simpa only [hd₀,norm_zero] using half_pos hδ))
  have hs := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).bound (div_pos (half_pos hδ) hC)
  simp only [zero_add,h₀,sub_zero] at hs
  filter_upwards [continuousAt_snd.eventually hb,continuousAt_snd.eventually ht,
    continuousAt_fst.eventually hs] with z h₁ h₂ h₃
  apply (abs_norm_sub_norm_le _ _).trans
  calc
    _ ≤ ‖L z.2 (f z.1) - L z.2 (D z.1)‖ + ‖L z.2 (D z.1) - z.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * (δ / 2 / C * ‖z.1‖) + δ / 2 * ‖z.1‖ := by
      apply add_le_add
      · rw [← map_sub]
        exact ((L z.2).le_of_opNorm_le h₁.le _).trans (mul_le_mul_of_nonneg_left h₃ hC.le)
      · exact ((L z.2).comp D - ContinuousLinearMap.id ℝ E).le_of_opNorm_le h₂.le z.1
    _ = _ := by rw [← mul_assoc,mul_div_cancel₀ _ hC.ne',← add_mul,add_halves]

/-- Project an observable onto the parameter space by a linear left inverse
of the common transverse differential, then take the norm. -/
def tubeObservation (J : E →ₗ[ℝ] F) (q : H → F) (g : H) : ℝ := ‖J.leftInverse (q g)‖

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]

/-- The observation may depend linearly on a differentiable displacement,
with coefficients varying continuously in the orbit parameters. -/
theorem IsTubeChart.of_linear {w : P → H} {p₀ : P} {q : H → F} {g : E × P → H}
    (hc : ∀ p, g (0,p) = w p) (hn : ∀ p, map g (𝓝 (0,p)) = 𝓝 (w p))
    {f : E → B} {D : E →L[ℝ] B} (h₀ : f 0 = 0) (hf : HasFDerivAt f D 0)
    {J : E →ₗ[ℝ] F} (hj : Function.Injective J) (L : P → B →ₗ[ℝ] F)
    (hL : ∀ x, Continuous fun p => L p x) (he : ∀ z, L p₀ (D z) = J z)
    (hq : ∀ z p, q (g (z,p)) = L p (f z)) : IsTubeChart w p₀ (tubeObservation J q) g := by
  refine ⟨hc,hn,?_⟩
  intro δ hδ
  let T (p : P) := (J.leftInverse.comp (L p)).toContinuousLinearMap
  have ht : Continuous T := continuous_clm_apply.mpr fun x =>
    J.leftInverse.continuous_of_finiteDimensional.comp (hL x)
  have ht₀ (z : E) : T p₀ (D z) = z := by
    change J.leftInverse (L p₀ (D z)) = _
    rw [he,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)]
  filter_upwards [variable_linear_estimate p₀ T ht ht₀ h₀ hf hδ] with z hz
  rw [tubeObservation,hq z.1 z.2]
  exact hz

section Columns
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A]

/-- A continuous change of the columns tested by the observation is allowed
provided it is the identity at the central parameter. -/
theorem IsTubeChart.of_columns {w : P → H} {p₀ : P} {q : H → ι → ι → A} {g : E × P → H}
    (hc : ∀ p, g (0,p) = w p) (hn : ∀ p, map g (𝓝 (0,p)) = 𝓝 (w p))
    {f : E → B} {D : E →L[ℝ] B} (h₀ : f 0 = 0) (hf : HasFDerivAt f D 0)
    {J : E →ₗ[ℝ] (ι → ι → A)} (hj : Function.Injective J)
    (M : B →ₗ[ℝ] (ι → ι → A)) (hM : ∀ z, M (D z) = J z)
    (R : P → ι → ι → A) (hR : ∀ j k, Continuous fun p => R p j k)
    (he : ∀ j, R p₀ j = Pi.single j 1)
    (hq : ∀ z p i j, q (g (z,p)) i j = ∑ k, M (f z) i k * R p j k) :
    IsTubeChart w p₀ (tubeObservation J q) g := by
  let L (p : P) : B →ₗ[ℝ] (ι → ι → A) := {
    toFun x i j := ∑ k, M x i k * R p j k
    map_add' x y := by ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' r x := by ext; simp [Finset.smul_sum] }
  apply IsTubeChart.of_linear hc hn h₀ hf hj L
  · intro x
    exact continuous_pi fun i => continuous_pi fun j => continuous_finsetSum _ fun k _ =>
      continuous_const.mul (hR j k)
  · intro z
    ext i j
    change ∑ k, M (D z) i k * R p₀ j k = _
    simp [hM,he,Pi.single_apply,mul_ite]
  · intro z p
    exact funext fun i => funext (hq z p i)
end Columns
end Langlands.Global.WeilSiegel
