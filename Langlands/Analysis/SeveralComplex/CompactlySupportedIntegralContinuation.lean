import Langlands.Analysis.SeveralComplex.CompactParameterEntireContinuation
import Langlands.Analysis.SeveralComplex.HolomorphicIntegralOnBall

/-!
# Joint continuation of integrals with compact support

Continuity of the norm of the integrand supplies local domination when all
integrands have a common compact support. An identity theorem then glues entire
spectral slices of a jointly holomorphic right half-plane family.
-/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology

namespace Langlands.Analysis.SeveralComplex

/-- Continuity of the joint norm and common compact support give the domination
needed for holomorphy of a parameter-dependent integral. -/
theorem differentiableOn_integral_of_commonCompactSupport
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : ℂ × ℂ → X → ℂ)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hhol : ∀ x, DifferentiableOn ℂ (fun p => f p x) U)
    (hmeas : ∀ p ∈ U, AEStronglyMeasurable (f p) μ)
    (hnorm : ContinuousOn (fun q : (ℂ × ℂ) × X => ‖f q.1 q.2‖) (U ×ˢ univ))
    {K : Set X} (hK : IsCompact K) (hzero : ∀ p ∈ U, ∀ x ∉ K, f p x = 0) :
    DifferentiableOn ℂ (fun p => ∫ x, f p x ∂μ) U := by
  intro p hp
  apply DifferentiableAt.differentiableWithinAt
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := (LinearEquiv.finTwoArrow ℂ ℂ).toContinuousLinearEquiv
  let t := e.symm p
  have hopen : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have ht : t ∈ e ⁻¹' U := by simpa [t] using hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t ht
  have hclosed : closedBall t (r / 2) ⊆ e ⁻¹' U :=
    (closedBall_subset_ball (by linarith)).trans hball
  let P := (e '' closedBall t (r / 2)) ×ˢ K
  have hP : IsCompact P := ((isCompact_closedBall t (r / 2)).image e.continuous).prod hK
  have hsub : P ⊆ U ×ˢ univ := by
    rintro ⟨q, x⟩ ⟨⟨s, hs, rfl⟩, _⟩
    exact ⟨hclosed hs, mem_univ x⟩
  obtain ⟨C, hC⟩ := hP.exists_bound_of_continuousOn (hnorm.mono hsub)
  have hb : Integrable (K.indicator fun _ => C) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hpar (s : Fin 2 → ℂ) (hs : s ∈ ball t (r / 2)) : e s ∈ U :=
    hclosed (ball_subset_closedBall hs)
  have hderiv : DifferentiableAt ℂ (fun s => ∫ x, f (e s) x ∂μ) t := by
    apply differentiableAt_integral_of_integrable_bound_on_ball μ
      (ε := r / 2) (f := fun s x => f (e s) x) (by positivity)
      (fun x => (hhol x).comp e.differentiable.differentiableOn hpar) hb
    intro s hs
    refine ⟨hmeas _ (hpar s hs), fun x => ?_⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        hC (e s, x) ⟨⟨s, ball_subset_closedBall hs, rfl⟩, hx⟩
    · simp [indicator_of_notMem hx, hzero _ (hpar s hs) x hx]
  simpa only [t, Function.comp_def, e.apply_symm_apply] using
    hderiv.comp p e.symm.differentiable.differentiableAt

/-- The entire spectral slices of a holomorphic right half-plane family are
jointly holomorphic. -/
theorem differentiable_of_entireSlices (F : ℂ × ℂ → ℂ) (H : ℂ → ℂ → ℂ) (σ : ℝ)
    (hF : DifferentiableOn ℂ F (univ ×ˢ {z : ℂ | σ < z.re}))
    (hH : ∀ u, Differentiable ℂ (H u))
    (hHF : ∀ u, EqOn (H u) (fun z => F (u, z)) {z : ℂ | σ < z.re}) :
    Differentiable ℂ (fun p : ℂ × ℂ => H p.1 p.2) := by
  let rightHalf : Set ℂ := {z : ℂ | σ < z.re}
  have hopen : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re
  have hs : ((σ + 1 : ℝ) : ℂ) ∈ rightHalf := by
    change σ < ((σ + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  intro p
  let translate (q : ℂ × ℂ) := (p.1 + q.1, q.2)
  let shift (q : ℂ × ℂ) := (q.1 - p.1, q.2)
  have htrans : Differentiable ℂ translate := by unfold translate; fun_prop
  have hshift : Differentiable ℂ shift := by unfold shift; fun_prop
  obtain ⟨N, hN, hNF⟩ := compactParameterJointEntireContinuation (F ∘ translate) σ
    (hF.comp htrans.differentiableOn (fun q hq => ⟨mem_univ _, hq.2⟩))
    ⟨1, one_pos, fun u _ => ⟨H (p.1 + u), hH _, hHF _⟩⟩
  have hp : shift p ∈ ball 0 (3 / 2 : ℝ) ×ˢ univ := by
    refine ⟨?_, mem_univ _⟩
    simp only [shift, sub_self]
    exact mem_ball_self (by norm_num)
  have ho : IsOpen (ball (0 : ℂ) (3 / 2 : ℝ) ×ˢ (univ : Set ℂ)) :=
    isOpen_ball.prod isOpen_univ
  refine ((hN _ hp).differentiableAt (ho.mem_nhds hp)).comp p hshift.differentiableAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hshift.continuous.continuousAt.eventually_mem (ho.mem_nhds hp)] with q hq
  have hslice : Differentiable ℂ (fun z => N ((shift q).1, z)) := by
    apply differentiableOn_univ.mp
    apply hN.comp (show DifferentiableOn ℂ (fun z => ((shift q).1, z)) univ by fun_prop)
    exact fun z _ => ⟨hq.1, mem_univ z⟩
  have heq : (fun z => N ((shift q).1, z)) = H q.1 := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hslice.analyticAt z)
      (fun z _ => (hH q.1).analyticAt z)
    apply eventually_of_mem (hopen.mem_nhds hs)
    intro z hz
    rw [hHF _ hz]
    simpa [translate, shift] using hNF
      (show ((shift q).1, z) ∈ ball 0 (3 / 2 : ℝ) ×ˢ rightHalf from ⟨hq.1, hz⟩)
  exact (congrFun heq q.2).symm

end Langlands.Analysis.SeveralComplex
