import Langlands.Global.ChartBallVolume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Leading volume on a fiber from a measure-preserving level chart -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory Module
open scoped Topology ENNReal

namespace Langlands.Global.WeilSiegel

variable {E X V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- An invertible strict derivative gives the additive volume coefficient
of the chart by transporting balls through the affine tangent map. -/
theorem hasBallImageVolume_of_equiv (μ : Measure X) [μ.IsAddHaarMeasure]
    {T : E → X} {D : E ≃L[ℝ] X} (hT : HasStrictFDerivAt T (D : E →L[ℝ] X) 0) :
    HasBallImageVolume T μ (finrank ℝ E) (μ.real (D '' ball 0 1)) := by
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let η := μ.map D.symm
  let : η.IsAddHaarMeasure := D.symm.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map μ
    D.symm.continuous D.continuous
  let A := fun x : E => T 0 + D x
  let p := fun x : X => D.symm (x - T 0)
  have hη (r : ℝ) : η (id '' ball 0 r) = μ (D '' ball 0 r) := by
    unfold η
    rw [image_id,Measure.map_apply D.symm.continuous.measurable measurableSet_ball]
    congr 1
    ext x
    exact ⟨fun hx => ⟨D.symm x,hx,D.apply_symm_apply _⟩, by
      rintro ⟨z,hz,rfl⟩; simpa using hz⟩
  have hA (r : ℝ) : η (id '' ball 0 r) = μ (A '' ball 0 r) := by
    rw [hη,← measure_preimage_add μ (T 0) (A '' ball 0 r)]
    congr 1
    ext x
    change _ ↔ T 0 + x ∈ A '' ball 0 r
    simp [A]
  have hvol : HasBallImageVolume A μ (finrank ℝ E) (μ.real (D '' ball 0 1)) := by
    have hid := hasBallImageVolume_id η
    have hu := hη 1
    rw [image_id] at hu
    refine ⟨hid.1.mono (fun r hr => by rwa [← hA]), ?_⟩
    simp only [measureReal_def,← hu]
    apply hid.2.congr'
    filter_upwards with r
    rw [measureReal_def,hA]
  have hpA (x) : p (A x) = x := by simp [p,A]
  have h₁ : HasChartNorm A p := fun δ hδ => Eventually.of_forall fun x => by
    rw [hpA,sub_self,abs_zero]; positivity
  have h₂ : HasChartNorm T p := by
    have ht := D.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E)
      (hT.hasFDerivAt.sub_const (T 0))
    refine hasChartNorm_of_hasFDerivAt (p := p) (f := T) ht (by simp [p]) ?_
    intro x
    simp
  have he : map A (𝓝 0) = map T (𝓝 0) := by
    rw [hT.map_nhds_eq_of_equiv]
    change map ((T 0 + ·) ∘ D) (𝓝 0) = _
    rw [← Filter.map_map,show map D (𝓝 0) = 𝓝 (D 0) from D.toHomeomorph.map_nhds_eq 0]
    simp
  exact hvol.transfer h₁ h₂ he

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The lift varies a level coordinate around `i`. It keeps the other chart
parameters fixed whenever they describe the selected point on the fiber. -/
structure IsFiberChartLift (Q : X → V) (F : V × P → X) (i : V) (g : E → X)
    (T : V × E → X) : Prop where
  level : ∀ z, Q (F z) = z.1
  local_data : ∀ᶠ z in 𝓝 (0 : V × E), Q (T z) = i + z.1 ∧ T (0,z.2) = g z.2 ∧
    ∀ y, F (i + z.1,y) = T z ↔ F (i,y) = g z.2

variable {Q : X → V} {F : V × P → X} {i : V} {g : E → X} {T : V × E → X}
    {D : (V × E) ≃L[ℝ] X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem IsFiberChartLift.balls (h : IsFiberChartLift Q F i g T)
    (hd : HasStrictFDerivAt T D.toContinuousLinearMap 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsOpen (T '' ball 0 r) ∧
      g '' ball 0 r = Q ⁻¹' {i} ∩ T '' ball 0 r ∧
      F ⁻¹' (T '' ball 0 r) = ball i r ×ˢ ((fun y => F (i,y)) ⁻¹' (g '' ball 0 r)) := by
  let : CompleteSpace (V × E) := FiniteDimensional.complete ℝ _
  let e := hd.toOpenPartialHomeomorph T
  have hs : e.source ∈ 𝓝 0 := e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs h.local_data)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hsmall := (ball_subset_ball hr.2.le).trans hsub
  have hprod (u : V) (x : E) : (u,x) ∈ ball (0 : V × E) r ↔ u ∈ ball 0 r ∧ x ∈ ball 0 r := by
    rw [← Prod.mk_zero_zero,← ball_prod_same]; rfl
  have hdist (u : V) : i + u ∈ ball i r ↔ u ∈ ball 0 r := by simp
  have hdata := fun (u : V) (x : E) (hu : u ∈ ball 0 r) (hx : x ∈ ball 0 r) =>
    (hsmall ((hprod u x).mpr ⟨hu,hx⟩)).2
  refine ⟨e.isOpen_image_of_subset_source isOpen_ball (fun _ hx => (hsmall hx).1),?_,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' := (hprod 0 x).mpr ⟨mem_ball_self hr.1,hx⟩
      obtain ⟨he,hg,_⟩ := (hsmall hx').2
      exact ⟨show Q (g x) = i by rw [← hg,he,add_zero],(0,x),hx',hg⟩
    · rintro ⟨hy,⟨u,x⟩,hx,rfl⟩
      have hu : i + u = i := (hsmall hx).2.1.symm.trans hy
      have : u = 0 := add_left_cancel (hu.trans (add_zero i).symm)
      subst u
      exact ⟨x,((hprod 0 x).mp hx).2,(hsmall hx).2.2.1.symm⟩
  · ext ⟨v,y⟩
    constructor
    · rintro ⟨⟨u,x⟩,hx,he⟩
      have hv : i + u = v := (hsmall hx).2.1.symm.trans ((congrArg Q he).trans (h.level (v,y)))
      subst v
      obtain ⟨hu,hx'⟩ := (hprod u x).mp hx
      exact ⟨(hdist u).mpr hu,x,hx',((hdata u x hu hx').2.2 y |>.mp he.symm).symm⟩
    · rintro ⟨hv,x,hx,hg⟩
      obtain ⟨u,rfl⟩ : ∃ u, v = i + u := ⟨v - i,by abel⟩
      have hu := (hdist u).mp hv
      exact ⟨(u,x),(hprod u x).mpr ⟨hu,hx⟩,((hdata u x hu hx).2.2 y |>.mpr hg.symm).symm⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem IsFiberChartLift.map_nhds (h : IsFiberChartLift Q F i g T)
    (hd : HasStrictFDerivAt T D.toContinuousLinearMap 0) :
    map g (𝓝 0) = 𝓝[Q ⁻¹' {i}] (g 0) := by
  have hz : T (0,0) = g 0 := h.local_data.self_of_nhds.2.1
  apply le_antisymm
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun x : E => ((0 : V),x)) (𝓝 0) (𝓝 0) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      have hs := hd.hasFDerivAt.continuousAt.tendsto.comp ht
      rw [← hz]
      exact hs.congr' ((ht.eventually h.local_data).mono fun x hx => hx.2.1)
    · have ht : Tendsto (fun x : E => ((0 : V),x)) (𝓝 0) (𝓝 0) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [ht.eventually h.local_data] with x hx
      change Q (g x) = i
      rw [← hx.2.1,hx.1,add_zero]
  · intro s hs
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hs)
    obtain ⟨r,hr,ho,he,_⟩ := ((Filter.Eventually.and (Ioo_mem_nhdsGT hε) (h.balls hd))).exists
    have hm : g 0 ∈ T '' ball 0 r := ⟨0,mem_ball_self hr.1,hz⟩
    refine mem_of_superset (inter_mem_nhdsWithin _ (ho.mem_nhds hm)) ?_
    rw [← he]
    exact image_subset_iff.mpr ((ball_subset_ball hr.2.le).trans hsub)

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace P]

/-- The leading mass on the fiber is the volume of the linearized full
chart divided by the volume of the level unit ball. -/
theorem IsFiberChartLift.volume (h : IsFiberChartLift Q F i g T)
    (hd : HasStrictFDerivAt T D.toContinuousLinearMap 0) (hQ : Measurable Q)
    {dv : Measure V} {μ : Measure X} {ν : Measure P}
    [dv.IsAddHaarMeasure] [μ.IsAddHaarMeasure] [SFinite ν]
    (hm : MeasurePreserving F (dv.prod ν) μ)
    (hf : Measurable (fun y => F (i,y))) :
    HasBallImageVolume g (ν.map (fun y => F (i,y))) (finrank ℝ E)
      (μ.real (D '' ball 0 1) / dv.real (ball 0 1)) := by
  let ξ := ν.map (fun y => F (i,y))
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, μ (T '' ball 0 r) = dv (ball 0 r) * ξ (g '' ball 0 r) := by
    filter_upwards [h.balls hd] with r hr
    obtain ⟨ho,hg,hpre⟩ := hr
    have hme : MeasurableSet (g '' ball 0 r) := hg.symm ▸
      (hQ (measurableSet_singleton i)).inter ho.measurableSet
    rw [← hm.measure_preimage ho.measurableSet.nullMeasurableSet,hpre,Measure.prod_prod,
      Measure.addHaar_ball_center dv i r,show ξ = _ from rfl,Measure.map_apply hf hme]
  have hT := hasBallImageVolume_of_equiv μ hd
  constructor
  · filter_upwards [self_mem_nhdsWithin,he,hT.1] with r hr heq hfin
    rw [heq] at hfin
    intro hh
    exact hfin (by rw [show ξ (g '' ball 0 r) = ∞ from hh,
      ENNReal.mul_top (measure_ball_pos dv 0 (show 0 < r from hr)).ne'])
  · have hv : dv.real (ball 0 1) ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨(measure_ball_pos dv 0 one_pos).ne',measure_ball_ne_top⟩
    apply (hT.2.div_const (dv.real (ball 0 1))).congr'
    filter_upwards [self_mem_nhdsWithin,he] with r hr heq
    have hr' : 0 < r := hr
    rw [measureReal_def,heq,Measure.addHaar_ball_of_pos dv 0 hr',ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr'.le _),Module.finrank_prod,pow_add]
    change (r ^ finrank ℝ V * dv.real (ball 0 1) * ξ.real (g '' ball 0 r)) / _ / _ =
      ξ.real (g '' ball 0 r) / _
    field_simp

end Langlands.Global.WeilSiegel
