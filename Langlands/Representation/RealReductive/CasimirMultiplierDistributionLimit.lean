import Langlands.Representation.RealReductive.CasimirMultiplierDistributionAction
import Langlands.Representation.RealReductive.CasimirMultiplierTestLimit

/-! # Weak convergence of the distribution multiplier -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory Set
open scoped Manifold ContDiff ENNReal InnerProductSpace Topology

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "D" => R.smoothTestFunctions
local notation "H" => Lp ℂ 2 μ
local notation "j" => R.smoothTestToL2 μ
local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "hS" => resolvent_isPositive X
local notation "hd" => denseRange_resolvent X (R.denseRange_smoothTestToL2 μ)
local notation "P" => B.shiftedCartanTestAction
local notation "S" => B.cartanTestResolvent μ
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "E" => R.kFiniteDistributionAlgebra
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local notation "M" => B.casimirMultiplierDistributionAction μ
local notation "W" => B.casimirWaveAverageOnTests μ

theorem shiftedCartanTestAction_commute_casimirWaveAverageOnTests (lam : ℝ) (α : CasimirMultiplier) :
    Commute P (W lam α) := by
  refine LinearMap.ext fun f => R.smoothTestToL2_injective μ (B.cartanTestResolvent_injective μ ?_)
  change S (j (P (W lam α f))) = S (j (W lam α (P f)))
  have he (q : D) : S (j (P q)) = j q := B.cartanTestResolvent_apply_sub_sumOfSquaresTestAction μ q
  have hc : Commute (B.cartanTestWaveAverage μ (1 - 2 * lam) α.profile
      α.contDiff_profile.continuous α.hasCompactSupport_profile) S :=
    ResolventWave.average_commute hS hd _ _ _ (Commute.refl _)
  rw [he, casimirWaveAverageOnTests, B.smoothTestToL2_cartanTestWaveAverageOnTests μ,
    B.smoothTestToL2_cartanTestWaveAverageOnTests μ, ← he f]
  exact DFunLike.congr_fun hc.eq (j (P f))

omit [μ.IsInvInvariant] in
private theorem exists_identity_eval :
    ∃ ℓ : H →L[ℂ] ℂ, ∀ f : D,
      ℓ (j ((P ^ (Module.finrank ℝ R.lieAlgebra + 1)) f)) = (f : G → ℂ) 1 := by
  let e := (j).comp (P ^ (Module.finrank ℝ R.lieAlgebra + 1))
  let ev : D →ₗ[ℂ] ℂ :=
    { toFun := fun f => (f : G → ℂ) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨C, _, hC⟩ := B.exists_norm_eval_le_shiftedCartanTestAction_pow μ
  have hbound : ∃ C : ℝ, ∀ f : D, ‖ev f‖ ≤ C * ‖e f‖ :=
    ⟨C, fun f => hC f 1⟩
  obtain ⟨ℓ, hℓ⟩ := StrongDual.exists_extension e.range (ev.compLeftInverse e)
  exact ⟨ℓ, fun f => (hℓ ⟨e f, LinearMap.mem_range_self e f⟩).trans
    (LinearMap.compLeftInverse_apply_of_bdd _ _ hbound f (e f) rfl)⟩

theorem tendsto_casimirWaveAverageOnTests_one (α : ℕ → CasimirMultiplier)
    (hα : ∀ F : ℝ → ℂ, Continuous F →
      Tendsto (fun n => ∫ t : ℝ, (α n).profile t * F t) atTop (𝓝 (F 0)))
    (lam : ℝ) (q : D) :
    Tendsto (fun n => (W lam (α n) q : G → ℂ) 1) atTop (𝓝 ((q : G → ℂ) 1)) := by
  obtain ⟨ℓ, hℓ⟩ := B.exists_identity_eval μ
  let m := Module.finrank ℝ R.lieAlgebra + 1
  let f := (P ^ m) q
  have he (n : ℕ) : (W lam (α n) q : G → ℂ) 1 = ℓ (j (W lam (α n) f)) := by
    have hc := (B.shiftedCartanTestAction_commute_casimirWaveAverageOnTests μ lam (α n)).pow_left m
    rw [← hℓ]
    exact congrArg (fun x => ℓ (j x)) (DFunLike.congr_fun hc.eq q)
  simp_rw [he]
  rw [← hℓ q]
  let w (t : ℝ) := ResolventWave.wave hS (1 - 2 * lam) t (j f)
  have hw : Continuous w := ResolventWave.continuous_wave_apply hS hd _ _
  have ht := hα (fun t => ℓ (w t)) (ℓ.continuous.comp hw)
  have hzero : w 0 = j f := by
    change ResolventWave.wave hS (1 - 2 * lam) 0 (j f) = j f
    rw [ResolventWave.wave_zero hS hd, one_apply_eq_self]
  rw [hzero] at ht
  refine ht.congr (fun n => ?_)
  rw [casimirWaveAverageOnTests, B.smoothTestToL2_cartanTestWaveAverageOnTests (μ := μ)]
  change _ = ℓ (ResolventWave.average hS hd (1 - 2 * lam) (α n).profile
    (α n).contDiff_profile.continuous (α n).hasCompactSupport_profile (j f))
  rw [ResolventWave.average_apply]
  have hi : Integrable (fun t : ℝ => (α n).profile t • w t) :=
    ((α n).contDiff_profile.continuous.smul hw).integrable_of_hasCompactSupport
      (α n).hasCompactSupport_profile.smul_right
  change (∫ t : ℝ, (α n).profile t * ℓ (w t)) = ℓ (∫ t : ℝ, (α n).profile t • w t)
  simpa only [map_smul, smul_eq_mul] using ℓ.integral_comp_comm hi

/-- The transpose of left convolution for the bilinear test pairing, obtained
by conjugating right convolution with inversion. -/
def leftConvolutionTranspose (a : E) : T :=
  let ha := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := μ) a.property
  R.invertSmoothTest.toLinearMap.comp (ha.rightTestAction.comp R.invertSmoothTest.toLinearMap)

omit [μ.Regular] [μ.IsInvInvariant] [μ.IsMulRightInvariant] in
theorem leftConvolutionTranspose_one (a : E) (q : D) :
    (leftConvolutionTranspose μ a q : G → ℂ) 1 = ((a : T) q : G → ℂ) 1 := by
  change R.rightConvolution (R.invertSmoothTest q) a (1 : G)⁻¹ = _
  simp only [rightConvolution, inv_one, one_mul, R.invertSmoothTest_apply, inv_inv]
  rw [distributionPairing, dite_eq_left q.2]

omit [μ.Regular] in
theorem integral_leftDistributionConvolutionTest_mul_eq_transpose (a : E) (k q : D) :
    (∫ x, (R.leftDistributionConvolutionTest k a : G → ℂ) x * (q : G → ℂ) x ∂μ) =
      ∫ x, (k : G → ℂ) x * (leftConvolutionTranspose μ a q : G → ℂ) x ∂μ := by
  have ha := IsIntegralExchange.of_mem_kFiniteDistributionAlgebra (μ := μ) a.property
  have h := ha.integral_rightTestAction_mul (R.kFiniteDistribution_commute_leftTranslateSmoothTest a)
    (R.invertSmoothTest q) (R.invertSmoothTest k)
  rw [← integral_inv_eq_self (fun x => (R.leftDistributionConvolutionTest k a : G → ℂ) x *
    (q : G → ℂ) x) μ, ← integral_inv_eq_self (fun x => (k : G → ℂ) x *
    (leftConvolutionTranspose μ a q : G → ℂ) x) μ]
  change (∫ x, (R.invertSmoothTest ((a : T) (R.invertSmoothTest k)) : G → ℂ) x⁻¹ *
    (q : G → ℂ) x⁻¹ ∂μ) = ∫ x, (k : G → ℂ) x⁻¹ *
    (R.invertSmoothTest (ha.rightTestAction (R.invertSmoothTest q)) : G → ℂ) x⁻¹ ∂μ
  simp only [R.invertSmoothTest_apply, inv_inv]
  simpa only [R.invertSmoothTest_apply, mul_comm] using h.symm

theorem tendsto_integral_casimirMultiplierDistributionAction_mul_test (α : ℕ → CasimirMultiplier)
    (hα : ∀ F : ℝ → ℂ, Continuous F →
      Tendsto (fun n => ∫ t : ℝ, (α n).profile t * F t) atTop (𝓝 (F 0)))
    (a : E) (q : D) :
    Tendsto (fun n => ∫ x, (M (α n) a : G → ℂ) x * (q : G → ℂ) x ∂μ)
      atTop (𝓝 (((a : T) q : G → ℂ) 1)) := by
  induction a using B.compactDistribution_induction μ with
  | he lam b hb =>
    have ht := B.tendsto_casimirWaveAverageOnTests_one μ α hα lam (leftConvolutionTranspose μ b q)
    rw [leftConvolutionTranspose_one] at ht
    refine ht.congr (fun n => ?_)
    rw [B.casimirMultiplierDistributionAction_of_eigen μ (α n) b hb]
    exact ((integral_leftDistributionConvolutionTest_mul_eq_transpose μ b
      (B.cartanWaveKernel μ (1 - 2 * lam) (α n).profile (α n).contDiff_profile
        (α n).hasCompactSupport_profile) q).trans
      (B.integral_cartanWaveKernel_mul_smoothTest μ _ _ _ _)).symm
  | hadd b c hb hc =>
    have hi (p : R.biKFiniteTestFunctions) : Integrable
        (fun g => (p : G → ℂ) g * (q : G → ℂ) g) μ :=
      (p.2.1.1.continuous.mul q.2.1.continuous).integrable_of_hasCompactSupport p.2.1.2.mul_right
    refine (hb.add hc).congr (fun n => ?_)
    rw [map_add, Submodule.coe_add]
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (hi _) (hi _)]

/-- Weak convergence against arbitrary smooth functions for a density on the
maximal compact subgroup. -/
theorem tendsto_integral_casimirMultiplierDistributionAction_mul (α : ℕ → CasimirMultiplier)
    (hrad : Tendsto (fun n => (α n).radius) atTop (𝓝 0))
    (hα : ∀ F : ℝ → ℂ, Continuous F →
      Tendsto (fun n => ∫ t : ℝ, (α n).profile t * F t) atTop (𝓝 (F 0)))
    {h : G → ℂ} (hh : Continuous (fun k : R.maximalCompact => h k)) (a : E)
    (ha : (a : T) = R.densityOperator h) {β : G → ℂ}
    (hβ : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ β) :
    Tendsto (fun n => ∫ g, (M (α n) a : G → ℂ) g * β g ∂μ)
      atTop (𝓝 (∫ k, h k * β k ∂R.maximalCompactHaar)) := by
  obtain ⟨q, U, -, hU, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact (R := R)
    (B.isCompact_cartanTube 1) hβ
  have ht := B.tendsto_integral_casimirMultiplierDistributionAction_mul_test μ α hα a q
  have he : ((a : T) q : G → ℂ) 1 = ∫ k, h k * β k ∂R.maximalCompactHaar := by
    rw [ha, R.densityOperator_apply hh]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [one_mul, hq (hU ⟨k, k.2, 0, R.pSpace.zero_mem, by simp, by simp⟩)]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hrad.eventually (gt_mem_nhds zero_lt_one)] with n hn
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  by_cases hg : (M (α n) a : G → ℂ) g = 0
  · simp [hg]
  have hs := B.tsupport_casimirMultiplierDistributionAction_subset μ (α n) a (subset_tsupport _ hg)
  dsimp only
  rw [hq (hU (B.cartanTube_mono (α n).radius_nonneg (le_of_lt hn) hs))]

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
