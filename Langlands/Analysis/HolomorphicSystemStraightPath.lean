import Langlands.Analysis.ContinuousPathLinearSystem
import Langlands.Analysis.HolomorphicContinuousFamily
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Straight paths for holomorphic linear systems -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology unitInterval

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

private def straightPoint (a z : ι → ℂ) (t : ℝ) : ι → ℂ :=
  (t : ℂ) • (z - a) + a

omit [Fintype ι] in
private theorem straightPoint_mem {U : Set (ι → ℂ)} (hconv : Convex ℝ U)
    {a z : ι → ℂ} (ha : a ∈ U) (hz : z ∈ U) (t : I) :
    straightPoint a z t ∈ U := by
  simpa only [straightPoint, AffineMap.lineMap_apply_module', Complex.coe_smul] using
    hconv.lineMap_mem ha hz t.property

variable {U : Set (ι → ℂ)} {a : ι → ℂ}
  {A : ι → (ι → ℂ) → E →L[ℂ] E}

/-- The coefficient of the pulled-back system along the segment from `a` to `z`. -/
def straightSystemPath (hconv : Convex ℝ U) (ha : a ∈ U)
    (hA : ∀ i, ContinuousOn (A i) U) (z : ι → ℂ) : C(I, E →L[ℂ] E) := by
  classical
  by_cases hz : z ∈ U
  · refine ⟨fun t => ∑ i, (z i - a i) • A i (straightPoint a z t), ?_⟩
    have hline : Continuous (fun t : I => straightPoint a z t) :=
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
        continuous_const).add continuous_const
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const (y := z i - a i)).smul
      ((hA i).comp_continuous hline (straightPoint_mem hconv ha hz))
  · exact 0

theorem straightSystemPath_apply (hconv : Convex ℝ U) (ha : a ∈ U)
    (hA : ∀ i, ContinuousOn (A i) U) {z : ι → ℂ} (hz : z ∈ U) (t : I) :
    straightSystemPath hconv ha hA z t =
      ∑ i, (z i - a i) • A i ((t : ℝ) • (z - a) + a) := by
  simp [straightSystemPath, hz, straightPoint, Complex.coe_smul]

theorem differentiableOn_straightSystemPath (hU : IsOpen U) (hconv : Convex ℝ U) (ha : a ∈ U)
    (hA : ∀ i, AnalyticOnNhd ℂ (A i) U) :
    DifferentiableOn ℂ (straightSystemPath hconv ha (fun i => (hA i).continuousOn)) U := by
  let T (t : I) : (ι → ℂ) →L[ℂ] ι → ℂ :=
    ((t : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)
  let D (z : ι → ℂ) (t : I) : (ι → ℂ) →L[ℂ] E →L[ℂ] E :=
    ∑ i, ((z i - a i) • (fderiv ℂ (A i) (straightPoint a z t)).comp (T t) +
      (ContinuousLinearMap.proj i).smulRight (A i (straightPoint a z t)))
  have hparam : Continuous (fun p : (ι → ℂ) × I => ((p.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have hseg : Continuous (fun p : (ι → ℂ) × I => straightPoint a p.1 p.2) :=
    (hparam.smul (continuous_fst.sub continuous_const)).add continuous_const
  have hsegU : MapsTo (fun p : (ι → ℂ) × I => straightPoint a p.1 p.2)
      (U ×ˢ (univ : Set I)) U :=
    fun p hp => straightPoint_mem hconv ha hp.1 p.2
  refine differentiableOn_continuousFamily hU (D := D) ?_ ?_
  · dsimp only [D, Function.uncurry]
    refine continuousOn_finsetSum Finset.univ ?_
    intro i _
    have hdiff := ((hA i).fderiv_of_isOpen hU).continuousOn.comp hseg.continuousOn hsegU
    have hT : Continuous (fun p : (ι → ℂ) × I => T p.2) := hparam.smul continuous_const
    have hscalar : Continuous (fun p : (ι → ℂ) × I => p.1 i - a i) :=
      ((continuous_apply i).comp continuous_fst).sub continuous_const
    have hsmulRight := (ContinuousLinearMap.smulRightL ℂ (ι → ℂ) (E →L[ℂ] E)
      (ContinuousLinearMap.proj i)).continuous
    exact (hscalar.continuousOn.smul (hdiff.clm_comp hT.continuousOn)).add
      (hsmulRight.comp_continuousOn ((hA i).continuousOn.comp hseg.continuousOn hsegU))
  · intro z hz t
    have hseg' : HasFDerivAt (fun w => straightPoint a w t) (T t) z :=
      (((hasFDerivAt_id z).sub_const a).const_smul (((t : ℝ) : ℂ))).add_const a
    have hdiff : HasFDerivAt (fun w =>
        ∑ i, (w i - a i) • A i (straightPoint a w t)) (D z t) z := by
      dsimp only [D]
      refine HasFDerivAt.fun_sum ?_
      intro i _
      have hproj : HasFDerivAt (fun w : ι → ℂ => w i - a i)
          (ContinuousLinearMap.proj i) z :=
        (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt.sub_const (a i)
      have hAi := ((hA i) _ (straightPoint_mem hconv ha hz t)).differentiableAt.hasFDerivAt
      exact hproj.smul (hAi.comp z hseg')
    apply hdiff.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    simpa only [straightPoint, Complex.coe_smul] using
      straightSystemPath_apply hconv ha (fun i => (hA i).continuousOn) hw t

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Solving the pulled-back equation and evaluating at the endpoint gives a holomorphic
function of the endpoint. -/
theorem differentiableOn_straightSystemEndpoint (hU : IsOpen U) (hconv : Convex ℝ U)
    (ha : a ∈ U) (hA : ∀ i, AnalyticOnNhd ℂ (A i) U) (v : E) :
    DifferentiableOn ℂ (fun z =>
      linearPathSolution (straightSystemPath hconv ha (fun i => (hA i).continuousOn) z) v 1) U := by
  let ev : C(I, E) →L[ℂ] E := ContinuousMap.evalCLM ℂ (1 : I)
  let f (B : C(I, E →L[ℂ] E)) := linearPathSolution B v
  change DifferentiableOn ℂ
    (ev ∘ f ∘ straightSystemPath hconv ha (fun i => (hA i).continuousOn)) U
  exact ev.differentiable.comp_differentiableOn
    ((differentiable_linearPathSolution v).comp_differentiableOn
      (differentiableOn_straightSystemPath hU hconv ha hA))

end Langlands.Analysis
