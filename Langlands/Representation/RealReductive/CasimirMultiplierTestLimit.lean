import Langlands.Analysis.LocalConvolutionContinuity
import Langlands.Representation.RealReductive.CasimirMultiplierProfile
import Langlands.Representation.RealReductive.CasimirMultiplierTestAction

/-! # Weak convergence of the Casimir multiplier on smooth tests -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

set_option autoImplicit false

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

private def asSmoothTest (f : R.biKFiniteTestFunctions) : D :=
  ⟨(f : G → ℂ), f.2.1⟩

private theorem tendsto_casimirWaveAverageOnTests_pairing (α : ℕ → CasimirMultiplier)
    (hα : ∀ F : ℝ → ℂ, Continuous F →
      Tendsto (fun n => ∫ t : ℝ, (α n).profile t * F t) atTop (𝓝 (F 0)))
    (lam : ℝ) (f : D) (ℓ : H →L[ℂ] ℂ) :
    Tendsto (fun n => ℓ (j (B.casimirWaveAverageOnTests μ lam (α n) f))) atTop (𝓝 (ℓ (j f))) := by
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

private theorem tendsto_casimirMultiplierTestAction_pairing (α : ℕ → CasimirMultiplier)
    (hα : ∀ F : ℝ → ℂ, Continuous F →
      Tendsto (fun n => ∫ t : ℝ, (α n).profile t * F t) atTop (𝓝 (F 0)))
    (f : R.biKFiniteTestFunctions) (ℓ : H →L[ℂ] ℂ) :
    Tendsto (fun n => ℓ (j (asSmoothTest (B.casimirMultiplierTestAction μ (α n) f))))
      atTop (𝓝 (ℓ (j (asSmoothTest f)))) := by
  obtain ⟨m, lam, ψ, hψ, hf⟩ :=
    B.exists_sum_compactCasimirTestEigenspace μ (asSmoothTest f) f.2
  have he (n : ℕ) : asSmoothTest (B.casimirMultiplierTestAction μ (α n) f) =
      ∑ i, B.casimirWaveAverageOnTests μ (lam i) (α n) (ψ i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact B.casimirMultiplierTestAction_eq_sum μ (α n) f lam ψ (fun i => (hψ i).2)
      (congrArg Subtype.val hf)
  simp_rw [he, map_sum]
  rw [hf, map_sum, map_sum]
  exact tendsto_finsetSum Finset.univ fun i _ =>
    B.tendsto_casimirWaveAverageOnTests_pairing μ α hα (lam i) (ψ i) ℓ

/-- The complex linear functional on `L²` given by integration against an
`L²` probe, with no conjugation on the probe in the integral. -/
def l2IntegralProbe {β : G → ℂ} (hβ : MemLp β 2 μ) : H →L[ℂ] ℂ :=
  innerSL ℂ (hβ.star.toLp _)

omit [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
theorem integral_smoothTest_mul_probe {β : G → ℂ} (hβ : MemLp β 2 μ) (f : D) :
    ∫ g, (f : G → ℂ) g * β g ∂μ = l2IntegralProbe μ hβ (j f) := by
  rw [l2IntegralProbe, innerSL_apply_apply, ← integral_mul_eq_inner μ β hβ (j f)]
  apply integral_congr_ae
  filter_upwards [R.smoothTestToL2_ae_eq μ f] with g hg
  rw [hg, mul_comm]

/-- Every sequence of shrinking profiles that converges weakly to the point
mass at zero gives convergence of the test multipliers against continuous probes. -/
theorem tendsto_integral_casimirMultiplierTestAction_mul (α : ℕ → CasimirMultiplier)
    (hrad : Tendsto (fun n => (α n).radius) atTop (𝓝 0))
    (hα : ∀ F : ℝ → ℂ, Continuous F →
      Tendsto (fun n => ∫ t : ℝ, (α n).profile t * F t) atTop (𝓝 (F 0)))
    (f : R.biKFiniteTestFunctions) {β : G → ℂ} (hβ : Continuous β) :
    Tendsto (fun n => ∫ g, (B.casimirMultiplierTestAction μ (α n) f : G → ℂ) g * β g ∂μ)
      atTop (𝓝 (∫ g, (f : G → ℂ) g * β g ∂μ)) := by
  let := R.t2Space
  obtain ⟨r, hr, hfr⟩ := B.exists_cartanTube_contains_isCompact f.2.1.2.isCompact
  let K := R.cartanTube B (r + 1)
  have hK : IsCompact K := B.isCompact_cartanTube _
  let βK := K.indicator β
  have hcs : HasCompactSupport βK := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by
      by_contra hn
      exact hx (indicator_of_notMem hn _)) hK.isClosed)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hβ.continuousOn
  have hβK : MemLp βK 2 μ := by
    apply hcs.memLp_of_bound (hβ.aestronglyMeasurable.indicator hK.measurableSet) (max M 0)
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [show βK x = β x from indicator_of_mem hx _]
      exact (hM x hx).trans (le_max_left _ _)
    · simp [βK, indicator_of_notMem hx]
  have hclip (ψ : G → ℂ) (hψ : tsupport ψ ⊆ K) :
      ∫ g, ψ g * βK g ∂μ = ∫ g, ψ g * β g ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ψ x * βK x = ψ x * β x
    by_cases hx : x ∈ K
    · rw [show βK x = β x from indicator_of_mem hx _]
    · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h))
      rw [hzero, zero_mul, zero_mul]
  have hmono {s : ℝ} (hs : 0 ≤ s) (hle : s ≤ r + 1) : R.cartanTube B s ⊆ K := by
    intro x hx
    exact (B.mem_cartanTube_iff_cartanRadius_le x (by positivity)).2
      (((B.mem_cartanTube_iff_cartanRadius_le x hs).1 hx).trans hle)
  have hlim := B.tendsto_casimirMultiplierTestAction_pairing μ α hα f (l2IntegralProbe μ hβK)
  have hall (ψ : R.biKFiniteTestFunctions) :
      l2IntegralProbe μ hβK (j (asSmoothTest ψ)) = ∫ g, (ψ : G → ℂ) g * βK g ∂μ :=
    (integral_smoothTest_mul_probe (R := R) μ hβK (asSmoothTest ψ)).symm
  simp_rw [hall] at hlim
  rw [hclip _ (hfr.trans (hmono hr (by linarith)))] at hlim
  refine hlim.congr' ?_
  filter_upwards [(tendsto_order.1 hrad).2 1 zero_lt_one] with n hn
  apply hclip
  exact (B.tsupport_casimirMultiplierTestAction_subset μ (α n) f hr hfr).trans
    (hmono (add_nonneg hr (α n).radius_nonneg) (by linarith))

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
