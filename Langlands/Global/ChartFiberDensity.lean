import Langlands.Global.ContinuousFiberDensity

/-! # Fiber densities in product coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace Langlands.Global.WeilSiegel

variable {E V P X Y : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [T2Space V]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [T2Space P]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [SecondCountableTopology E] [SecondCountableTopology V] [SecondCountableTopology P]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [LocallyCompactSpace P] [LocallyCompactSpace X]

variable (j : V × P → E) (dp : Measure P) (ν : Y → Measure X) (f : E × X → ℂ)

/-- The density obtained by integrating on the two fibers at a pair of levels. -/
def chartFiberDensity (z : V × Y) : ℂ :=
  ∫ u, f u ∂(dp.map (fun p => j (z.1,p))).prod (ν z.2)

omit [MeasurableSpace E] [BorelSpace E] [T2Space E] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology E] [SecondCountableTopology V] [SecondCountableTopology P]
    [SecondCountableTopology X] [LocallyCompactSpace P] [LocallyCompactSpace X] in
theorem compact_support_chart_test (hs : HasCompactSupport f)
    (hp : IsCompact (j ⁻¹' (Prod.fst '' tsupport f))) :
    HasCompactSupport (fun z : (V × X) × P => f (j (z.1.1,z.2),z.1.2)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((hp.prod (hs.isCompact.image continuous_snd)).image
      (show Continuous (fun z : (V × P) × X => ((z.1.1,z.2),z.1.2)) by fun_prop))
  rintro ⟨⟨v,x⟩,p⟩ h
  have hm : (j (v,p),x) ∈ tsupport f := subset_tsupport _ h
  exact ⟨((v,p),x), ⟨⟨_, hm, rfl⟩, ⟨_, hm, rfl⟩⟩, rfl⟩

variable [IsFiniteMeasureOnCompacts dp] [SFinite dp]
    [∀ y, IsFiniteMeasureOnCompacts (ν y)] [∀ y, SFinite (ν y)]

omit [T2Space E] [MeasurableSpace V] [BorelSpace V] [T2Space V] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [SecondCountableTopology E]
    [SecondCountableTopology V] [SecondCountableTopology Y] [LocallyCompactSpace P]
    [LocallyCompactSpace X] in
private theorem chartFiberDensity_eq (hj : Continuous j) (hc : Continuous f)
    (hs : HasCompactSupport (fun z : (V × X) × P => f (j (z.1.1,z.2),z.1.2))) (z : V × Y) :
    chartFiberDensity j dp ν f z = ∫ x, ∫ p, f (j (z.1,p),x) ∂dp ∂ν z.2 := by
  let g : P → E := fun p => j (z.1,p)
  have hg : Continuous g := hj.comp (continuous_const.prodMk continuous_id')
  have hmap : MeasurePreserving (fun w : X × P => (g w.2,w.1)) ((ν z.2).prod dp)
      ((dp.map g).prod (ν z.2)) :=
    ((show MeasurePreserving g dp (dp.map g) from ⟨hg.measurable,rfl⟩).prod
      (MeasurePreserving.id (ν z.2))).comp Measure.measurePreserving_swap
  have hcs : HasCompactSupport (fun w : X × P => f (g w.2,w.1)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image
      (show Continuous (fun w : (V × X) × P => (w.1.2,w.2)) by fun_prop))
    exact fun w hw => ⟨((z.1,w.1),w.2), subset_tsupport _ hw, rfl⟩
  have hi := (hc.comp ((hg.comp continuous_snd).prodMk continuous_fst)).integrable_of_hasCompactSupport
    (μ := (ν z.2).prod dp) hcs
  unfold chartFiberDensity
  change (∫ u, f u ∂(dp.map g).prod (ν z.2)) = _
  rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable hc.aestronglyMeasurable]
  exact MeasureTheory.integral_prod _ hi

omit [T2Space E] [SecondCountableTopology E] [SecondCountableTopology V] in
/-- Product disintegration when the first level map admits a measure-preserving chart
whose inverse images of compact sets are compact over the support of the test. -/
theorem HasContinuousFiberDensity.chart {q : X → Y} {μ : Measure X} {ρ : Measure Y}
    (hd : HasContinuousFiberDensity q μ ρ ν) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ρ] [SFinite μ] [SFinite ρ]
    {dv : Measure V} [IsFiniteMeasureOnCompacts dv] [SFinite dv]
    {de : Measure E} [SFinite de] (hj : Continuous j)
    (hm : MeasurePreserving j (dv.prod dp) de) (q₀ : E → V) (hq₀ : Continuous q₀)
    (he : ∀ w, q₀ (j w) = w.1) (hq : Continuous q) (hc : Continuous f)
    (hs : HasCompactSupport f) (hp : IsCompact (j ⁻¹' (Prod.fst '' tsupport f))) :
    Continuous (chartFiberDensity j dp ν f) ∧ HasCompactSupport (chartFiberDensity j dp ν f) ∧
      ∀ k : V × Y → ℂ, Continuous k → (∫ z, f z * k (q₀ z.1,q z.2) ∂de.prod μ) =
        ∫ z, chartFiberDensity j dp ν f z * k z ∂dv.prod ρ := by
  let F : (V × X) × P → ℂ := fun z => f (j (z.1.1,z.2),z.1.2)
  let H : V × X → ℂ := fun z => ∫ p, F (z,p) ∂dp
  have hFc : Continuous F := by unfold F; fun_prop
  have hFs : HasCompactSupport F := compact_support_chart_test j f hs hp
  have hHc : Continuous H :=
    (continuous_fiber_integral (fun _ : Unit => dp) (fun _ _ _ => continuous_const) F hFc hFs).comp
      (continuous_id'.prodMk (continuous_const (y := ())))
  have hHs : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (hFs.isCompact.image continuous_fst)
    intro z hz
    by_contra he'
    apply hz
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun p => by
      by_contra h
      exact he' ⟨(z,p), subset_tsupport _ h, rfl⟩
  rw [show chartFiberDensity j dp ν f = (fun z : V × Y => ∫ x, H (z.1,x) ∂ν z.2) from
    funext (chartFiberDensity_eq j dp ν f hj hc hFs)]
  refine ⟨continuous_fiber_integral ν (fun g hg hs' => (hd.2 g hg hs').1) H hHc hHs,
    compact_support_fiber_integral ν q hq hd.1 hHs, ?_⟩
  intro k hk
  rw [← hd.integral_prod ν dv hq H hHc hHs k hk]
  have hmp : MeasurePreserving (fun z : (V × X) × P => (j (z.1.1,z.2),z.1.2))
      ((dv.prod μ).prod dp) (de.prod μ) :=
    (hm.prod (MeasurePreserving.id μ)).comp
      (((measurePreserving_prodAssoc dv dp μ).symm MeasurableEquiv.prodAssoc).comp
        (((MeasurePreserving.id dv).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc dv μ dp)))
  have hck : Continuous (fun z : E × X => f z * k (q₀ z.1,q z.2)) := by fun_prop
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hck.aestronglyMeasurable]
  have hi := (hck.comp (show Continuous (fun z : (V × X) × P => (j (z.1.1,z.2),z.1.2)) by
    fun_prop)).integrable_of_hasCompactSupport (μ := (dv.prod μ).prod dp) hFs.mul_right
  erw [MeasureTheory.integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∫ p, F (z,p) * k (q₀ (j (z.1,p)),q z.2) ∂dp) = H z * k (z.1,q z.2)
  simp only [he, integral_mul_const, H]

end Langlands.Global.WeilSiegel
