import Langlands.Analysis.HolomorphicSystemStraightPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Holomorphic linear systems along segments with a moving base point -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology unitInterval

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The point with parameter `t` on the complex line from `L z + a` to `z`. -/
def affineBasePathPoint (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) (a z : (ι → ℂ)) (t : ℂ) : (ι → ℂ) :=
  t • (z - (L z + a)) + (L z + a)

variable {U : Set (ι → ℂ)} {A : ι → (ι → ℂ) → E →L[ℂ] E} (L : (ι → ℂ) →L[ℂ] (ι → ℂ)) (a : (ι → ℂ))

/-- Pull back a linear system to the straight path whose initial point is `L z + a`
and whose endpoint is `z`. -/
def affineBaseSystemPath
    (hseg : ∀ z ∈ U, ∀ t : I, affineBasePathPoint L a z (t : ℝ) ∈ U)
    (hA : ∀ i, ContinuousOn (A i) U) (z : (ι → ℂ)) : C(I, E →L[ℂ] E) := by
  classical
  by_cases hz : z ∈ U
  · refine ⟨fun t => ∑ i, (z i - (L z + a) i) • A i (affineBasePathPoint L a z (t : ℝ)), ?_⟩
    have hline : Continuous (fun t : I => affineBasePathPoint L a z (t : ℝ)) :=
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
        continuous_const).add continuous_const
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const (y := z i - (L z + a) i)).smul
        ((hA i).comp_continuous hline (hseg z hz))
  · exact 0

theorem affineBaseSystemPath_apply
    (hseg : ∀ z ∈ U, ∀ t : I, affineBasePathPoint L a z (t : ℝ) ∈ U)
    (hA : ∀ i, ContinuousOn (A i) U) {z : (ι → ℂ)} (hz : z ∈ U) (t : I) :
    affineBaseSystemPath L a hseg hA z t =
      ∑ i, (z i - (L z + a) i) • A i (affineBasePathPoint L a z (t : ℝ)) := by
  simp [affineBaseSystemPath, hz]

theorem differentiableOn_affineBaseSystemPath (hU : IsOpen U)
    (hseg : ∀ z ∈ U, ∀ t : I, affineBasePathPoint L a z (t : ℝ) ∈ U)
    (hA : ∀ i, AnalyticOnNhd ℂ (A i) U) :
    DifferentiableOn ℂ (affineBaseSystemPath L a hseg (fun i => (hA i).continuousOn)) U := by
  let line (p : (ι → ℂ) × ℂ) := affineBasePathPoint L a p.1 p.2
  let V := line ⁻¹' U
  let C (p : (ι → ℂ) × ℂ) := ∑ i, (p.1 i - (L p.1 + a) i) • A i (line p)
  have hfst (p : (ι → ℂ) × ℂ) : AnalyticAt ℂ Prod.fst p :=
    (ContinuousLinearMap.fst ℂ (ι → ℂ) ℂ).analyticAt p
  have hbase (p : (ι → ℂ) × ℂ) : AnalyticAt ℂ (fun q => L q.1 + a) p :=
    ((L.analyticAt p.1).comp (hfst p)).add analyticAt_const
  have hline (p : (ι → ℂ) × ℂ) : AnalyticAt ℂ line p :=
    (((ContinuousLinearMap.snd ℂ (ι → ℂ) ℂ).analyticAt p).smul
      ((hfst p).sub (hbase p))).add (hbase p)
  have hV : IsOpen V :=
    hU.preimage (continuous_iff_continuousAt.mpr fun p => (hline p).continuousAt)
  have hC : AnalyticOnNhd ℂ C V := by
    intro p hp
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
    let coord : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hproj : AnalyticAt ℂ (fun q : (ι → ℂ) × ℂ => q.1 i) p :=
      (coord.analyticAt p.1).comp (hfst p)
    have hinit : AnalyticAt ℂ (fun q : (ι → ℂ) × ℂ => (L q.1 + a) i) p :=
      (((coord.comp L).analyticAt p.1).comp (hfst p)).add analyticAt_const
    have hdiff := hproj.sub hinit
    exact hdiff.smul (((hA i) (line p) hp).comp (hline p))
  let point (p : (ι → ℂ) × I) : (ι → ℂ) × ℂ := (p.1, ((p.2 : ℝ) : ℂ))
  have hpoint : Continuous point :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
  have hmap : MapsTo point (U ×ˢ (univ : Set I)) V := fun p hp => hseg p.1 hp.1 p.2
  let j : (ι → ℂ) →L[ℂ] (ι → ℂ) × ℂ := ContinuousLinearMap.inl ℂ (ι → ℂ) ℂ
  let D (z : ι → ℂ) (t : I) := (fderiv ℂ C (point (z, t))).comp j
  refine differentiableOn_continuousFamily hU (D := D) ?_ ?_
  · exact ((hC.fderiv_of_isOpen hV).continuousOn.comp
      hpoint.continuousOn hmap).clm_comp continuousOn_const
  · intro z hz t
    have ht : point (z, t) ∈ V := hseg z hz t
    have hder := (hC _ ht).differentiableAt.hasFDerivAt
    have hj : HasFDerivAt (fun w : (ι → ℂ) => (w, ((t : ℝ) : ℂ))) j z :=
      hasFDerivAt_prodMk_left z _
    apply (hder.comp z hj).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact affineBaseSystemPath_apply L a hseg (fun i => (hA i).continuousOn) hw t

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem differentiable_linearPathSolution_uncurry :
    Differentiable ℂ
      (fun p : C(I, E →L[ℂ] E) × E => linearPathSolution p.1 p.2) := by
  let T (p : C(I, E →L[ℂ] E) × E) := 1 - linearPathIntegral p.1
  have hlin : Differentiable ℂ (fun p : C(I, E →L[ℂ] E) × E => linearPathIntegral p.1) :=
    ((linearPathIntegral (E := E)).comp (ContinuousLinearMap.fst ℂ (C(I, E →L[ℂ] E)) E)).differentiable
  have hT : Differentiable ℂ T := by
    exact Differentiable.const_sub (𝕜 := ℂ)
      (f := fun p : C(I, E →L[ℂ] E) × E => linearPathIntegral p.1)
      hlin (1 : C(I, E) →L[ℂ] C(I, E))
  have hInv : Differentiable ℂ (fun p => Ring.inverse (T p)) := by
    intro p
    have hu : IsUnit (T p) := isUnit_one_sub_linearPathIntegral p.1
    have hInvAt : DifferentiableAt ℂ Ring.inverse (T p) :=
      differentiableAt_inverse (𝕜 := ℂ) (R := C(I, E) →L[ℂ] C(I, E)) (x := T p) hu
    exact DifferentiableAt.comp (𝕜 := ℂ) (g := Ring.inverse) (f := T) p hInvAt (hT p)
  let init : C(I, E →L[ℂ] E) × E →L[ℂ] C(I, E) :=
    (ContinuousLinearMap.const (R := ℂ) (M := E) I).comp (ContinuousLinearMap.snd ℂ _ _)
  change Differentiable ℂ (fun p => Ring.inverse (T p) (init p))
  exact Differentiable.clm_apply (𝕜 := ℂ) (c := fun p => Ring.inverse (T p))
    (u := ⇑init) hInv init.differentiable

/-- The endpoint of the transported path is holomorphic when the system and the
initial value depend holomorphically on the parameter. -/
theorem differentiableOn_linearPathSolution_endpoint
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {s : Set Y}
    {B : Y → C(I, E →L[ℂ] E)} {v : Y → E}
    (hB : DifferentiableOn ℂ B s) (hv : DifferentiableOn ℂ v s) :
    DifferentiableOn ℂ (fun z => linearPathSolution (B z) (v z) 1) s := by
  let ev : C(I, E) →L[ℂ] E := ContinuousMap.evalCLM ℂ (1 : I)
  let solve (p : C(I, E →L[ℂ] E) × E) := linearPathSolution p.1 p.2
  change DifferentiableOn ℂ ((ev ∘ solve) ∘ fun z => (B z, v z)) s
  exact (ev.differentiable.comp
    (differentiable_linearPathSolution_uncurry (E := E))).comp_differentiableOn (hB.prodMk hv)

/-- A differentiable path satisfying the differential equation agrees with the
integral equation solution at every point of the interval. -/
theorem linearPathSolution_apply_eq_of_hasDerivAt (B : C(I, E →L[ℂ] E)) (g : ℝ → E)
    (hg : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), HasDerivAt g (B ⟨t, ht⟩ (g t)) t) (t : I) :
    linearPathSolution B (g 0) t = g t := by
  have hc : ContinuousOn g (Icc (0 : ℝ) 1) := fun s hs =>
    (hg s hs).continuousAt.continuousWithinAt
  let f : C(I, E) := ⟨fun s => g s, hc.comp_continuous continuous_subtype_val Subtype.property⟩
  have heq : f = linearPathSolution B (g 0) := (eq_linearPathSolution_iff B (g 0) f).2 (by
    ext s
    change g s = g 0 + linearPathIntegral B f s
    rw [linearPathIntegral_apply]
    have hcont : Continuous (fun u : ℝ => IccExtend zero_le_one B u (IccExtend zero_le_one f u)) :=
      B.continuous.Icc_extend'.clm_apply f.continuous.Icc_extend'
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.property.1
      (hc.mono (Icc_subset_Icc_right s.property.2)) (fun u hu => by
        have hu' := Icc_subset_Icc_right s.property.2 (Ioo_subset_Icc_self hu)
        rw [IccExtend_of_mem zero_le_one B hu', IccExtend_of_mem zero_le_one f hu']
        exact hg u hu')
      (hcont.intervalIntegrable 0 s)
    rw [hint]
    abel)
  exact (congrArg (fun p : C(I, E) => p t) heq).symm

end Langlands.Analysis
