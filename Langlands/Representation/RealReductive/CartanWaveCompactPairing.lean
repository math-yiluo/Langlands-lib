import Langlands.Representation.RealReductive.CartanWaveScalarPairing
import Langlands.Representation.RealReductive.CompactCasimirTestCovariance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Module

/-!
# Compact Casimir covariance in wave pairings

Differentiating compact translations in the Haar pairing lets the compact
Casimir pass through any bounded operator commuting with those translations.
-/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular]

local notation "D₀" => R.smoothTestFunctions
local notation "H" => Lp ℂ 2 μ
local notation "j" => R.smoothTestToL2 μ

/-- Right translation along a one-parameter subgroup of the maximal compact. -/
def compactExpTranslate (Y : R.realKAlgebra) (t : ℝ) : D₀ ≃ₗ[ℂ] D₀ :=
  R.rightTranslateSmoothTestEquiv (R.exp (t • (Y : R.lieAlgebra)))

private theorem inner_smoothTestToL2_right {f : D₀} (v : H) :
    ⟪v, j f⟫_ℂ = ∫ g, (f : G → ℂ) g * star (v g) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [R.smoothTestToL2_ae_eq μ f] with g hg
  rw [hg, RCLike.inner_apply]
  rfl

theorem hasDerivAt_inner_compactExpTranslate (Y : R.realKAlgebra) (v : H) (f : D₀) :
    HasDerivAt (fun t : ℝ => ⟪v, j (R.compactExpTranslate Y t f)⟫_ℂ)
      ⟪v, j (R.invariantTestDerivative Y f)⟫_ℂ 0 := by
  let := R.t2Space
  let d := R.invariantTestDerivative Y f
  let γ (t : ℝ) := R.exp (t • (Y : R.lieAlgebra))
  let u (t : ℝ) (g : G) := (f : G → ℂ) (g * γ t) * star (v g)
  let u' (t : ℝ) (g : G) := (d : G → ℂ) (g * γ t) * star (v g)
  have hγ (t : ℝ) : γ t ∈ R.maximalCompact := R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t Y.2)
  have hF (t : ℝ) : ⟪v, j (R.compactExpTranslate Y t f)⟫_ℂ = ∫ g, u t g ∂μ :=
    R.inner_smoothTestToL2_right μ v
  have hD : ⟪v, j d⟫_ℂ = ∫ g, u' 0 g ∂μ := by
    rw [R.inner_smoothTestToL2_right μ v]
    simp only [u', γ, zero_smul, R.exp_zero, mul_one]
  have hcont (p : D₀) (t : ℝ) : Continuous (fun g : G => (p : G → ℂ) (g * γ t)) :=
    p.2.1.continuous.comp (continuous_id.mul continuous_const)
  have hm (p : D₀) (t : ℝ) :
      AEStronglyMeasurable (fun g : G => (p : G → ℂ) (g * γ t) * star (v g)) μ :=
    (hcont p t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v).star
  have hu₀ : Integrable (u 0) μ := by
    refine (MeasureTheory.L2.integrable_inner v (j (R.compactExpTranslate Y 0 f))).congr ?_
    filter_upwards [R.smoothTestToL2_ae_eq μ (R.compactExpTranslate Y 0 f)] with g hg
    rw [RCLike.inner_apply, hg]
    rfl
  let K := tsupport (d : G → ℂ) * (R.maximalCompact : Set G)
  have hK : IsCompact K := d.2.2.isCompact.mul R.isCompact_maximalCompact
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hnorm : Integrable (K.indicator fun g => ‖v g‖) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (((Lp.memLp v).restrict K).norm.integrable (by norm_num))
  obtain ⟨C, hC⟩ := d.2.1.continuous.bounded_above_of_compact_support d.2.2
  have hbound (g : G) (t : ℝ) : ‖u' t g‖ ≤ C * K.indicator (fun g => ‖v g‖) g := by
    by_cases hg : g ∈ K
    · rw [indicator_of_mem hg]
      simp only [u', norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hC (g * γ t)) (norm_nonneg _)
    · have hnot : g * γ t ∉ tsupport (d : G → ℂ) :=
        fun h => hg ⟨g * γ t, h, (γ t)⁻¹, R.maximalCompact.inv_mem (hγ t), mul_inv_cancel_right _ _⟩
      simp only [u', image_eq_zero_of_notMem_tsupport hnot, zero_mul, norm_zero,
        indicator_of_notMem hg, mul_zero, le_rfl]
  have hder (g : G) (t : ℝ) : HasDerivAt (fun s => u s g) (u' t g) t :=
    (R.hasDerivAt_mul_exp_smul (fun x =>
      R.hasDerivAt_mul_exp_invariantTestDerivative Y f x) g t).mul_const _
  change HasDerivAt (fun t : ℝ => ⟪v, j (R.compactExpTranslate Y t f)⟫_ℂ) ⟪v, j d⟫_ℂ 0
  rw [hD]
  simp_rw [hF]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall (hm f)) hu₀ (hm d 0)
    (Eventually.of_forall fun g t _ => hbound g t) (hnorm.const_mul C)
    (Eventually.of_forall fun g t _ => hder g t)).2

variable {R} (B : R.CasimirForm) [μ.IsMulRightInvariant]

local notation "K" => R.maximalCompact
local notation "C" => B.compactCasimirTestAction

private theorem inner_op_invariantTestDerivative (L : H →L[ℂ] H)
    (hL : ∀ k : K, Commute L (rightTranslateL2 μ (k : G)).toLinearIsometry.toContinuousLinearMap)
    (Y : R.realKAlgebra) (f q : D₀) :
    ⟪L (j (R.invariantTestDerivative Y f)), j q⟫_ℂ =
      -⟪L (j f), j (R.invariantTestDerivative Y q)⟫_ℂ := by
  let γ (t : ℝ) : K := ⟨R.exp (t • (Y : R.lieAlgebra)),
    R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t Y.2)⟩
  let F (t : ℝ) := ⟪L (j (R.compactExpTranslate Y t f)), j q⟫_ℂ
  let Q (t : ℝ) := ⟪L (j f), j (R.compactExpTranslate Y (-t) q)⟫_ℂ
  have hF : HasDerivAt F ⟪L (j (R.invariantTestDerivative Y f)), j q⟫_ℂ 0 := by
    have h := R.hasDerivAt_inner_compactExpTranslate μ Y (L.adjoint (j q)) f
    have h' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
    simpa only [F, Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      inner_conj_symm, ContinuousLinearMap.adjoint_inner_right] using h'
  have hQ : HasDerivAt Q (-⟪L (j f), j (R.invariantTestDerivative Y q)⟫_ℂ) 0 := by
    have h := R.hasDerivAt_inner_compactExpTranslate μ Y (L (j f)) q
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    simpa only [Q, neg_zero, Function.comp_def, neg_one_smul] using
      h.scomp_of_eq 0 hn (by simp)
  have he (t : ℝ) : F t = Q t := by
    let e := rightTranslateL2 μ (γ t : G)
    have h₁ : j (R.compactExpTranslate Y t f) = e (j f) :=
      R.smoothTestToL2_rightTranslateSmoothTestEquiv μ _ _
    have h₂ : e (j (R.compactExpTranslate Y (-t) q)) = j q := by
      rw [← R.smoothTestToL2_rightTranslateSmoothTestEquiv μ (γ t : G)]
      congr 1
      apply Subtype.ext
      funext g
      simp only [compactExpTranslate, rightTranslateSmoothTestEquiv_apply, rightTranslateTest_apply, γ]
      rw [mul_assoc, ← R.exp_add_smul, add_neg_cancel, zero_smul, R.exp_zero, mul_one]
    have hp : L (e (j f)) = e (L (j f)) := DFunLike.congr_fun (hL (γ t)).eq (j f)
    calc
      F t = ⟪e (L (j f)), e (j (R.compactExpTranslate Y (-t) q))⟫_ℂ := by
        dsimp only [F]
        rw [h₁, hp, h₂]
      _ = Q t := e.inner_map_map _ _
  exact hF.unique (hQ.congr_of_eventuallyEq (Eventually.of_forall he))

theorem inner_op_compactCasimirTestAction (L : H →L[ℂ] H)
    (hL : ∀ k : K, Commute L (rightTranslateL2 μ (k : G)).toLinearIsometry.toContinuousLinearMap)
    (f q : D₀) :
    ⟪L (j (C f)), j q⟫_ℂ = ⟪L (j f), j (C q)⟫_ℂ := by
  rw [B.compactCasimirTestAction_apply, B.compactCasimirTestAction_apply, map_sum j, map_sum j,
    map_sum L, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y := B.compactBasis i
  rw [inner_op_invariantTestDerivative μ L hL Y,
    inner_op_invariantTestDerivative μ L hL Y, neg_neg]

namespace CasimirForm

variable [μ.IsHaarMeasure]

local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "P" => B.shiftedCartanTestAction
local notation "hS" => resolvent_isPositive X
local notation "hd" => denseRange_resolvent X (R.denseRange_smoothTestToL2 μ)
local notation "W" => ResolventWave.wave hS

/-- In the weak wave equation, the compact Casimir on the probe can
be replaced by its scalar on the initial test. The probe then only
needs the local equation for the full Casimir. -/
theorem inner_cartanTestWaveAverage_eq_transform_mul_of_local_casimir
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s)
    (α : CasimirMultiplier) {r : ℝ} (hr : 0 ≤ r) {lam : ℝ}
    {f : D₀} (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r) (hflam : C f = (lam : ℂ) • f)
    (q : D₀) (z : ℂ)
    (hq : EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
      ((z • q : D₀) : G → ℂ) (R.cartanTube B (r + (α.radius + 1)))) :
    ⟪j f, B.cartanTestWaveAverage μ (1 - 2 * lam) α.profile α.contDiff_profile.continuous
      α.hasCompactSupport_profile (j q)⟫_ℂ = α.transform z * ⟪j f, j q⟫_ℂ := by
  let b : ℝ := 1 - 2 * lam
  let Ω := R.envelopingTestAction (R.casimir Y s)
  have he : (b : ℂ) • q - P q = Ω q + (2 : ℂ) • (C q - (lam : ℂ) • q) := by
    rw [shiftedCartanTestAction, LinearMap.sub_apply, Module.End.one_apply,
      B.sumOfSquaresTestAction_eq_casimir_add_two hY, LinearMap.add_apply, two_nsmul,
      LinearMap.add_apply]
    dsimp only [b, Ω]
    push_cast
    module
  apply B.inner_cartanTestWaveAverage_eq_transform_mul_of_weakEquation μ b α f q z
  intro t ht
  have ht' : |t| ≤ α.radius + 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hsub : R.cartanTube B (r + |t|) ⊆ R.cartanTube B (r + (α.radius + 1)) :=
    fun g hg => (B.mem_cartanTube_iff_cartanRadius_le g (by linarith [α.radius_nonneg])).mpr
      (((B.mem_cartanTube_iff_cartanRadius_le g (add_nonneg hr (abs_nonneg t))).mp hg).trans
        (add_le_add_right ht' _))
  have hC : B.cartanWavePairing μ b f (C q) t = (lam : ℂ) * B.cartanWavePairing μ b f q t := by
    have hcov (k : K) : Commute (W b t) (rightTranslateL2 μ (k : G)).toLinearIsometry.toContinuousLinearMap :=
      ResolventWave.wave_commute hS hd (B.cartanTestResolvent_commute_rightCompact μ k) b t
    calc
      B.cartanWavePairing μ b f (C q) t = ⟪W b t (j (C f)), j q⟫_ℂ :=
        (inner_op_compactCasimirTestAction μ B (W b t) hcov f q).symm
      _ = _ := by
        rw [hflam, map_smul j, map_smul (W b t), inner_smul_left, Complex.conj_ofReal]
        rfl
  rw [he, cartanWavePairing, map_add j, map_smul j, map_sub j, map_smul j,
    inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right]
  change B.cartanWavePairing μ b f (Ω q) t +
    2 * (B.cartanWavePairing μ b f (C q) t - (lam : ℂ) * B.cartanWavePairing μ b f q t) = _
  rw [hC, sub_self, mul_zero, add_zero]
  exact B.cartanWavePairing_eq_mul_of_eqOn_cartanTube μ b hr hf (Ω q) q z t (hq.mono hsub)

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
