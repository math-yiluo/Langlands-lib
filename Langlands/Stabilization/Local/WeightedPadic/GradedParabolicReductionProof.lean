import Langlands.Stabilization.Local.WeightedPadic.GradedParabolicTransport
import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceReduction
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Passing the parabolic comparison to twisted traces -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis BaseChange
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}

private theorem trace_transport (C : SourceLevi M L) (D : SourceLevi M N)
    (x : rationalPoints M.G) (E : Transport C D x)
    (π : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) (A : Module.End ℂ π)
    (hπ : π.IsAdmissible) (c : ℝ≥0) (hc : L.D.dg.map E.f = c • N.D.dg)
    (k : SchwartzBruhat (rationalPoints L.G)) (g : SchwartzBruhat (rationalPoints N.G))
    (hg : ∀ m, g (E.f m * E.a) = (c : ℂ) * ((M.D.ω x : ℂ) * k m)) :
    transported C D x π A E hπ k = twistedDistribution N.D.dg π.representation hπ A g := by
  let e := E.f.toHomeomorph.trans (Homeomorph.mulRight E.a)
  have hr : N.D.dg.map (· * E.a) = N.D.dg := by
    have h1 : Measure.modularCharacterFun E.a = 1 :=
      HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one N.D.reductive _
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h1, one_smul]
  have he : L.D.dg.map e = c • N.D.dg := by
    change L.D.dg.map ((· * E.a) ∘ E.f) = _
    rw [← Measure.map_map (measurable_mul_const _) (show Measurable E.f from
      E.f.continuous.measurable), hc,
      Measure.map_smul, hr]
    exact (measurable_mul_const _).aemeasurable
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  let hρ := isAdmissible_comp_continuousMulEquiv _ E.f hπ
  change Hecke.integratedAction L.D.dg (π.representation.comp E.f.toMonoidHom) hρ.1 k
      ((M.D.ω x : ℂ) • π.representation E.a (A v)) =
    Hecke.integratedAction N.D.dg π.representation hπ.1 g (A v)
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro l
  change l (Hecke.integratedAction _ _ _ _ _) = l (Hecke.integratedAction _ _ _ _ _)
  rw [Hecke.integratedAction_dual, Hecke.integratedAction_dual]
  let H (n : rationalPoints N.G) := l (π.representation n (A v))
  let t : SchwartzBruhat (rationalPoints N.G) := Hecke.TestFunction.pullback e.symm k
  have ht (n : rationalPoints N.G) : g n = (c : ℂ) * ((M.D.ω x : ℂ) * t n) := by
    obtain ⟨m,rfl⟩ := e.surjective n
    change g (E.f m * E.a) = _ * (_ * k (e.symm (e m)))
    rw [e.symm_apply_apply, hg]
  calc
    _ = ∫ m, ((M.D.ω x : ℂ) * t (e m)) * H (e m) ∂L.D.dg := by
      apply integral_congr_ae
      filter_upwards with m
      change k m * l (π.representation (E.f m) (_ • π.representation E.a (A v))) =
        ((M.D.ω x : ℂ) * k (e.symm (e m))) * l (π.representation (E.f m * E.a) (A v))
      rw [e.symm_apply_apply, map_smul, map_smul, map_mul]
      change k m * ((M.D.ω x : ℂ) * _) = (_ * _) * l (π.representation (E.f m)
        (π.representation E.a (A v)))
      ring
    _ = ∫ n, ((M.D.ω x : ℂ) * t n) * H n ∂L.D.dg.map e :=
      (integral_map_equiv e.toMeasurableEquiv (fun n => ((M.D.ω x : ℂ) * t n) * H n)).symm
    _ = _ := by
      rw [he, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with n
      rw [ht, mul_assoc (c : ℂ)]

/-- Transport the test, then apply density to its difference from the second constant term. -/
theorem parabolicConjugationReduction : ParabolicConjugationReduction.{u} := by
  intro orbital density F _ _ _ _ _ M L N _ _ hN C D x E π A hπ hA
  apply LinearMap.ext
  intro f
  obtain ⟨c, hc, he⟩ := exists_eq_smul_of_isHaarMeasure (L.D.dg.map E.f) N.D.dg
  let e := E.f.toHomeomorph.trans (Homeomorph.mulRight E.a)
  let k := C.L.chart.constantTest M.D.ω M.D.continuous f
  let g := (c : ℂ) • ((M.D.ω x : ℂ) • Hecke.TestFunction.pullback e.symm k)
  have hg (m : rationalPoints L.G) : g (E.f m * E.a) = (c : ℂ) * ((M.D.ω x : ℂ) * k m) := by
    change (c : ℂ) * ((M.D.ω x : ℂ) * k (e.symm (e m))) = _
    rw [e.symm_apply_apply]
  have hz := orbital C D x E c hc he f g hg
  let T := twistedDistribution N.D.dg π.representation hπ A
  change transported C D x π A E hπ k = T (D.L.chart.constantTest M.D.ω M.D.continuous f)
  rw [trace_transport C D x E π A hπ c he k g hg]
  change T g = _
  rw [← sub_eq_zero, ← map_sub]
  apply density N hN T
  · intro n t
    exact twistedDistribution_pullback_of_intertwines N.D.dg π.representation hπ A
      (rationalPoints.map N.α.hom) n (N.D.ω n : ℂ)
      (HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one N.D.reductive _) (hA n) t
  · intro p
    apply (TraceCriterion.normalized_zero_iff (M := N) p _).mp
    exact (iInf_le (fun i => LinearMap.ker (N.tests.orbital i)) p : N.tests.kernel ≤ _) hz

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
