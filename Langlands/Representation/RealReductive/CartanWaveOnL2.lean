import Langlands.Representation.RealReductive.CartanEnvelopingTestBounds
import Langlands.Representation.RealReductive.SmoothCartanTestWave
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Smooth representatives for Cartan wave averages in Haar `L²`

Applying one minus the sum of squares to a wave average differentiates
its time profile. Graph norm estimates give continuous extensions of all
the invariant derivatives of the averaged wave to Haar `L²`.
-/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "D₀" => R.smoothTestFunctions
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

/-- View a smooth compactly supported test function as a bounded continuous function. -/
def smoothTestToBoundedContinuous : D₀ →ₗ[ℂ] G →ᵇ ℂ where
  toFun f :=
    let h := f.2.1.continuous.bounded_above_of_compact_support f.2.2
    BoundedContinuousFunction.ofNormedAddCommGroup f f.2.1.continuous h.choose h.choose_spec
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  map_smul' _ _ := BoundedContinuousFunction.ext fun _ => rfl

@[simp] theorem smoothTestToBoundedContinuous_apply (f : D₀) (g : G) :
    R.smoothTestToBoundedContinuous f g = (f : G → ℂ) g :=
  rfl

variable {R}

namespace CasimirForm

variable (B : R.CasimirForm) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

local notation "H" => Lp ℂ 2 μ
local notation "j" => R.smoothTestToL2 μ
local notation "S" => B.cartanTestResolvent μ
local notation "P" => B.shiftedCartanTestAction
local notation "A₀" => B.cartanTestWaveAverage μ
local notation "A₁" => B.cartanTestWaveAverageOnTests μ

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
theorem cartanTestResolvent_injective : Injective S :=
  resolvent_injective (B.sumOfSquaresTestDerivative μ) (R.denseRange_smoothTestToL2 μ)

theorem shiftedCartanTestAction_cartanTestWaveAverageOnTests (b : ℝ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (f : D₀) :
    P (A₁ b a ha.continuous hc f) =
      A₁ b (ResolventWave.profileOperator b a) (ResolventWave.contDiff_profileOperator b ha).continuous
        (ResolventWave.hasCompactSupport_profileOperator b hc) f := by
  apply R.smoothTestToL2_injective μ
  apply B.cartanTestResolvent_injective μ
  rw [show S (j (P (A₁ b a ha.continuous hc f))) = j (A₁ b a ha.continuous hc f) from
      B.cartanTestResolvent_apply_sub_sumOfSquaresTestAction μ _,
    B.smoothTestToL2_cartanTestWaveAverageOnTests μ,
    B.smoothTestToL2_cartanTestWaveAverageOnTests μ]
  have h := ResolventWave.average_eq_resolvent_mul
    (resolvent_isPositive (B.sumOfSquaresTestDerivative μ))
    (denseRange_resolvent (B.sumOfSquaresTestDerivative μ) (R.denseRange_smoothTestToL2 μ))
    b ha hc
  exact congrArg (fun F : H →L[ℂ] H => F (j f)) h

theorem exists_shiftedCartanTestAction_pow_cartanTestWaveAverageOnTests
    (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (m : ℕ) :
    ∃ (q : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q),
      tsupport q ⊆ tsupport a ∧
      ∀ f : D₀, (P ^ m) (A₁ b a ha.continuous hc f) = A₁ b q hq.continuous hqc f := by
  induction m with
  | zero => exact ⟨a, ha, hc, Subset.rfl, fun f => by rw [pow_zero, Module.End.one_apply]⟩
  | succ m ih =>
    obtain ⟨q, hq, hqc, hs, hpow⟩ := ih
    exact ⟨ResolventWave.profileOperator b q, ResolventWave.contDiff_profileOperator b hq,
      ResolventWave.hasCompactSupport_profileOperator b hqc,
      (ResolventWave.tsupport_profileOperator_subset b q).trans hs, fun f => by
        rw [pow_succ', Module.End.mul_apply, hpow,
          B.shiftedCartanTestAction_cartanTestWaveAverageOnTests μ b hq hqc]⟩

private theorem bounded_enveloping_cartanTestWaveAverageOnTests
    (b : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (u : U) :
    ∃ C : ℝ, ∀ f : D₀,
      ‖R.smoothTestToBoundedContinuous (R.envelopingTestAction u (A₁ b a ha.continuous hc f))‖ ≤
        C * ‖j f‖ := by
  obtain ⟨m, C, hC, hbound⟩ := B.exists_norm_eval_envelopingTestAction_le μ u
  obtain ⟨q, hq, hqc, _, hpow⟩ :=
    B.exists_shiftedCartanTestAction_pow_cartanTestWaveAverageOnTests μ b ha hc m
  refine ⟨C * ‖A₀ b q hq.continuous hqc‖, fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr
    (fun g => ?_)⟩
  rw [R.smoothTestToBoundedContinuous_apply]
  refine (hbound (A₁ b a ha.continuous hc f) g).trans ?_
  rw [hpow, B.smoothTestToL2_cartanTestWaveAverageOnTests μ, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((A₀ b q hq.continuous hqc).le_opNorm _) hC

/-- The averaged wave followed by an enveloping derivative, extended to a
bounded continuous function for every Haar `L²` input. -/
def cartanWaveEnvelopingBCF (b : ℝ) (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (u : U) : H →L[ℂ] G →ᵇ ℂ :=
  (R.smoothTestToBoundedContinuous.comp
    ((R.envelopingTestAction u).comp (A₁ b a ha.continuous hc))).extendOfNorm j

theorem cartanWaveEnvelopingBCF_smoothTestToL2 (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (u : U) (f : D₀) (g : G) :
    B.cartanWaveEnvelopingBCF μ b a ha hc u (j f) g =
      (R.envelopingTestAction u (A₁ b a ha.continuous hc f) : G → ℂ) g := by
  unfold cartanWaveEnvelopingBCF
  rw [LinearMap.extendOfNorm_eq (R.denseRange_smoothTestToL2 μ)]
  · rfl
  · exact B.bounded_enveloping_cartanTestWaveAverageOnTests μ b ha hc u

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
private theorem exists_smoothTestToL2_seq_tendsto (v : H) :
    ∃ f : ℕ → D₀, Tendsto (fun n => j (f n)) atTop (𝓝 v) := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp (R.denseRange_smoothTestToL2 μ v)
  choose f hf using hx
  exact ⟨f, by simpa only [hf] using ht⟩

private theorem tendstoUniformly_enveloping_cartanTestWaveAverageOnTests (b : ℝ)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (u : U) {f : ℕ → D₀} {v : H}
    (hf : Tendsto (fun n => j (f n)) atTop (𝓝 v)) :
    TendstoUniformly (fun n => (R.envelopingTestAction u (A₁ b a ha.continuous hc (f n)) : G → ℂ))
      (B.cartanWaveEnvelopingBCF μ b a ha hc u v : G → ℂ) atTop := by
  let F := B.cartanWaveEnvelopingBCF μ b a ha hc u
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((F.continuous.tendsto v).comp hf)
  have he (n : ℕ) : (F (j (f n)) : G → ℂ) =
      (R.envelopingTestAction u (A₁ b a ha.continuous hc (f n)) : G → ℂ) :=
    funext (B.cartanWaveEnvelopingBCF_smoothTestToL2 μ b ha hc u (f n))
  simpa only [Function.comp_def, he] using h

theorem contMDiff_cartanWaveEnvelopingBCF (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (u : U) (v : H) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (B.cartanWaveEnvelopingBCF μ b a ha hc u v : G → ℂ) := by
  let F (z : U) : G → ℂ := B.cartanWaveEnvelopingBCF μ b a ha hc z v
  let step (Y : R.lieAlgebra) (z : U) := gen ((1 : ℂ) ⊗ₜ[ℝ] Y) * z
  obtain ⟨f, hf⟩ := exists_smoothTestToL2_seq_tendsto (R := R) μ v
  let q (z : U) (n : ℕ) := R.envelopingTestAction z (A₁ b a ha.continuous hc (f n))
  have hlim (z : U) : TendstoUniformly (fun n => (q z n : G → ℂ)) (F z) atTop :=
    B.tendstoUniformly_enveloping_cartanTestWaveAverageOnTests μ b ha hc z hf
  apply R.contMDiff_of_hasDerivAt_exp F step (fun z =>
    (B.cartanWaveEnvelopingBCF μ b a ha hc z v).continuous) _ u
  intro z Y g
  let γ : ℝ → G := fun t => g * R.exp (t • Y)
  have hD (n : ℕ) (t : ℝ) :
      HasDerivAt ((q z n : G → ℂ) ∘ γ) ((q (step Y z) n : G → ℂ) (γ t)) t := by
    have h := R.hasDerivAt_mul_exp_smul
      (fun x => R.hasDerivAt_mul_exp_invariantTestDerivative Y (q z n) x) g t
    simpa only [q, step, map_mul, Module.End.mul_apply, invariantTestDerivative, γ,
      Function.comp_def] using h
  have hDlim := hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    ((hlim (step Y z)).comp γ).tendstoLocallyUniformly.tendstoLocallyUniformlyOn
    (Eventually.of_forall fun n t _ => hD n t)
    (fun t _ => ((hlim z).comp γ).tendsto_at t) (mem_univ (0 : ℝ))
  simpa only [γ, Function.comp_def, zero_smul, R.exp_zero, mul_one] using hDlim

theorem cartanTestWaveAverage_ae_eq_cartanWaveEnvelopingBCF (b : ℝ) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (v : H) :
    (A₀ b a ha.continuous hc v : G → ℂ) =ᵐ[μ]
      (B.cartanWaveEnvelopingBCF μ b a ha hc (1 : U) v : G → ℂ) := by
  let F := B.cartanWaveEnvelopingBCF μ b a ha hc (1 : U)
  obtain ⟨f, hf⟩ := exists_smoothTestToL2_seq_tendsto (R := R) μ v
  have hW := ((A₀ b a ha.continuous hc).continuous.tendsto v).comp hf
  obtain ⟨s, hs, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hW).exists_seq_tendsto_ae
  have hUF := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((F.continuous.tendsto v).comp hf)
  have hrep (n : ℕ) : (A₀ b a ha.continuous hc (j (f n)) : G → ℂ) =ᵐ[μ]
      (F (j (f n)) : G → ℂ) := by
    rw [← B.smoothTestToL2_cartanTestWaveAverageOnTests μ b a ha.continuous hc (f n)]
    refine (R.smoothTestToL2_ae_eq μ _).trans (Eventually.of_forall fun g => ?_)
    symm
    simpa only [map_one, Module.End.one_apply] using
      B.cartanWaveEnvelopingBCF_smoothTestToL2 μ b ha hc (1 : U) (f n) g
  filter_upwards [hAE, ae_all_iff.2 hrep] with g hlim hrep
  have hlim' := (hUF.tendsto_at g).comp hs.tendsto_atTop
  have hseq : (fun n => (A₀ b a ha.continuous hc (j (f (s n))) : G → ℂ) g) =
      fun n => F (j (f (s n))) g := funext fun n => hrep (s n)
  dsimp only [Function.comp_apply] at hlim
  rw [hseq] at hlim
  exact tendsto_nhds_unique hlim hlim'

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
