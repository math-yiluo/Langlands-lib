import Langlands.Stabilization.Local.WeightedCharacters.RankOne
import Langlands.Stabilization.Local.WeightedCharacters.PairedRatioProof

/-! # Regularity and weighted integrability on the line -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Global.FunctionalEquationComparison
open Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory Filter
open scoped _root_.Topology

universe u v

namespace OppositeWeights

variable {ι : Type v} {N : ι → ℕ} (D : OppositeWeights ι N)

theorem regularPair_normal (z : ℂ) : MeromorphicNFAt D.regularPair z :=
  meromorphicNFOn_toMeromorphicNFOn _ Set.univ (Set.mem_univ z)

theorem regularPair_eq : MeromorphicEq D.regularPair
    (pairedLogDeriv (weightRatio D.L) (weightRatio D.M)) := by
  have hf := (weightRatio_nonzero D.forward.nonzeroMeromorphic).1
  have hg := (weightRatio_nonzero D.backward.nonzeroMeromorphic).1
  have hm : MeromorphicOn (pairedLogDeriv (weightRatio D.L) (weightRatio D.M)) Set.univ := by
    intro z _
    have hn : MeromorphicAt (fun w => logDeriv (weightRatio D.M) (-w)) z :=
      ((hg.deriv.div hg) (-z)).comp_analyticAt (g := fun w => -w) (by fun_prop)
    exact (((hf.deriv.div hf) z).add hn).div analyticAt_const.meromorphicAt
  exact fun z => hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)

theorem regularPair_analytic (hN : ∀ i, 1 < N i) {z : ℂ} (hz : z.re = 0) :
    AnalyticAt ℂ D.regularPair z := by
  obtain ⟨H, ha, he, -⟩ := (((pairedRatio N hN D.p _ D.L D.M D.forward D.backward).2
    (fun _ => rfl)).2 z hz).2
  have h := ((D.regularPair_normal z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    ha.meromorphicNFAt).mp ((D.regularPair_eq z).trans he)
  exact (analyticAt_congr h).mpr ha

theorem regularPair_scaled (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, (|D.slope| : ℝ) * D.regularPair (D.slope * w) =
      maximalWeight |D.slope| D.L (D.slope * w) +
      maximalWeight |D.slope| D.M (-(D.slope * w)) := by
  have ht : Tendsto (fun w : ℂ => D.slope * w) (𝓝[≠] z) (𝓝[≠] (D.slope * z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he => hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.ne) he)
  filter_upwards [ht.eventually (D.regularPair_eq (D.slope * z))] with w hw
  rw [hw]
  unfold maximalWeight pairedLogDeriv
  ring

end OppositeWeights

theorem rankOne_regular : RankOneStatement.{u,v} := by
  intro ι N hN I _ D
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    unfold rankOne
    apply MeromorphicAt.fun_sum
    intro i _
    exact analyticAt_const.meromorphicAt.mul (((D i).regularPair_normal _).comp_analyticAt
      (g := fun w : ℂ => (D i).slope * w) (by fun_prop)).meromorphicAt
  · intro z
    filter_upwards [eventually_all.mpr fun i => (D i).regularPair_scaled z] with w hw
    exact Finset.sum_congr rfl fun i _ => hw i
  · intro z hz
    unfold rankOne
    refine Finset.analyticAt_fun_sum _ ?_
    intro i _
    have h : ((D i).slope * z).re = 0 := by simp [hz]
    exact analyticAt_const.mul (((D i).regularPair_analytic hN h).comp
      (f := fun w : ℂ => (D i).slope * w) (by fun_prop))
  · intro n hn μ _
    have h (i : I) : WeightedL1 μ
        (fun x : ℝ => (|(D i).slope| : ℝ) * (D i).regularPair ((D i).slope * (x * Complex.I)))
        (n i) := by
      let e := (LinearEquiv.smulOfNeZero ℝ ℝ (D i).slope (D i).ne).toContinuousLinearEquiv
      have he (x : ℝ) : e x = (D i).slope * x := rfl
      simpa only [Function.comp_def, he, Complex.ofReal_mul, mul_assoc] using
        ((hn i).comp_equiv μ e).const_mul (↑|(D i).slope|)
    unfold WeightedL1 rankOne
    simp_rw [Finset.sum_div]
    exact integrable_finsetSum _ fun i hi => (h i).mono (Finset.le_sup hi)

end Langlands.Stabilization.Local.WeightedCharacters
