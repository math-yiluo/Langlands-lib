import Langlands.Global.ChartBallVolume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Comparing two local parametrizations through a common linear projection -/
noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped Topology

namespace Langlands.Global.WeilSiegel

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace H] {f : E → H} {g : F → H}

/-- The parametrization covers neighborhoods and embeds small balls with open image. -/
structure IsOpenBallChart (f : E → H) : Prop where
  nhds : map f (𝓝 0) = 𝓝 (f 0)
  balls : ∀ᶠ r : ℝ in 𝓝[>] 0, IsOpen (f '' ball 0 r) ∧ InjOn f (ball 0 r)

omit [FiniteDimensional ℝ F] in
private theorem projection_injOn {p : H → F} {D : E ≃L[ℝ] F}
    (hd : HasStrictFDerivAt (p ∘ f) (D : E →L[ℝ] F) 0) (hf : map f (𝓝 0) = 𝓝 (f 0)) :
    ∃ s ∈ 𝓝 (f 0), InjOn p s := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ _
  let e := hd.toOpenPartialHomeomorph (p ∘ f)
  refine ⟨f '' e.source,?_,?_⟩
  · rw [← hf]
    exact image_mem_map (e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg f (e.injOn hx hy hxy)

omit [FiniteDimensional ℝ F] in
/-- Local injectivity of the observation transfers the inverse function theorem
from observed coordinates back to the target. -/
theorem isOpenBallChart_of_projection {p : H → F} {D : E ≃L[ℝ] F}
    (hd : HasStrictFDerivAt (p ∘ f) (D : E →L[ℝ] F) 0) (hc : ContinuousAt f 0)
    (hp : Continuous p) {s : Set H} (hs : s ∈ 𝓝 (f 0)) (hi : InjOn p s) :
    IsOpenBallChart f := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ _
  let e := hd.toOpenPartialHomeomorph (p ∘ f)
  have hO := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hs)
  have him (U : Set E) (hu : U ⊆ f ⁻¹' interior s) :
      f '' U = interior s ∩ p ⁻¹' (e '' U) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hu hx,x,hx,rfl⟩
    · rintro ⟨hy,x,hx,he⟩
      exact ⟨x,hx,hi (interior_subset (hu hx)) (interior_subset hy) he⟩
  constructor
  · refine le_antisymm hc ?_
    intro u hu
    have hm : f ⁻¹' u ∩ f ⁻¹' interior s ∈ 𝓝 0 := inter_mem (mem_map.mp hu) (hc hO)
    have hn : e '' (f ⁻¹' u ∩ f ⁻¹' interior s) ∈ 𝓝 (p (f 0)) := by
      change _ ∈ 𝓝 ((p ∘ f) 0)
      rw [← hd.map_nhds_eq_of_equiv]
      exact image_mem_map hm
    have ht := inter_mem hO (hp.continuousAt.preimage_mem_nhds hn)
    rw [← him _ inter_subset_right] at ht
    exact mem_of_superset ht (image_subset_iff.mpr inter_subset_left)
  · have he : e.source ∈ 𝓝 0 := e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem he (hc hO))
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hu := (ball_subset_ball hr.2.le).trans hsub
    rw [him _ (hu.trans inter_subset_right)]
    exact ⟨isOpen_interior.inter ((e.isOpen_image_of_subset_source isOpen_ball
      (hu.trans inter_subset_left)).preimage hp), fun _ hx _ hy hxy =>
      e.injOn (hu hx).1 (hu hy).1 (congrArg p hxy)⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_projection (M : E →L[ℝ] G) (hi : Function.Injective M) :
    ∃ P : G →L[ℝ] E, ∀ z, P (M z) = z := by
  obtain ⟨P,hP⟩ := M.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨P.toContinuousLinearMap,fun z => DFunLike.congr_fun hP z⟩

/-- An injective strict derivative suffices for injectivity on small balls. -/
theorem eventually_injOn_ball_of_strict {k : E → G} {M : E →L[ℝ] G}
    (h : HasStrictFDerivAt k M 0) (hi : Function.Injective M) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, InjOn k (ball 0 r) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ _
  obtain ⟨P,hP⟩ := exists_projection M hi
  have hd : HasStrictFDerivAt (P ∘ k) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 := by
    rw [show ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) = P.comp M from
      ContinuousLinearMap.ext fun z => (hP z).symm]
    exact P.hasStrictFDerivAt.comp _ h
  let e := hd.toOpenPartialHomeomorph (P ∘ k)
  have he : e.source ∈ 𝓝 0 := e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hu := (ball_subset_ball hr.2.le).trans hsub
  exact fun _ hx _ hy hxy => e.injOn (hu hx) (hu hy) (congrArg P hxy)

/-- Equal injective first variations up to an isometry yield a common observed
norm. If the first parametrization covers neighborhoods, so does the second. -/
theorem exists_common_ballCharts {o : H → G} {M : E →L[ℝ] G} (ho : Continuous o)
    (i : F ≃L[ℝ] E) (hi : ∀ z, ‖i z‖ = ‖z‖) (hm : Function.Injective M)
    (hf : HasStrictFDerivAt (o ∘ f) M 0)
    (hg : HasStrictFDerivAt (o ∘ g) (M.comp i.toContinuousLinearMap) 0)
    (he : f 0 = g 0) (hn : map f (𝓝 0) = 𝓝 (f 0)) (hc : ContinuousAt g 0) :
    IsOpenBallChart f ∧ IsOpenBallChart g ∧ ∃ p : H → E, HasChartNorm f p ∧ HasChartNorm g p := by
  obtain ⟨P,hP⟩ := exists_projection M hm
  let p : H → E := fun x => P (o x) - P (o (f 0))
  have hp : Continuous p := (P.continuous.comp ho).sub continuous_const
  have hu : HasStrictFDerivAt (p ∘ f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 := by
    rw [show ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) = P.comp M from
      ContinuousLinearMap.ext fun z => (hP z).symm]
    exact (P.hasStrictFDerivAt.comp _ hf).sub_const _
  have hv : HasStrictFDerivAt (p ∘ g) (i : F →L[ℝ] E) 0 := by
    rw [show (i : F →L[ℝ] E) = P.comp (M.comp i.toContinuousLinearMap) from
      ContinuousLinearMap.ext fun z => (hP (i z)).symm]
    exact (P.hasStrictFDerivAt.comp _ hg).sub_const _
  obtain ⟨s,hs,hs'⟩ := projection_injOn hu hn
  have hz : p (f 0) = 0 := sub_self _
  exact ⟨isOpenBallChart_of_projection hu hn.le hp hs hs',
    isOpenBallChart_of_projection hv hc hp (he ▸ hs) hs',p,
    hasChartNorm_of_hasFDerivAt hu.hasFDerivAt hz (fun _ => rfl),
    hasChartNorm_of_hasFDerivAt hv.hasFDerivAt (he ▸ hz) hi⟩

end Langlands.Global.WeilSiegel
