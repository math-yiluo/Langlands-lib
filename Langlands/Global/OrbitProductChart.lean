import Langlands.Global.OpenBallChart
import Langlands.Global.OrbitRectangle

/-! # Product neighborhoods and rectangles in orbit coordinates -/
noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace Langlands.Global.WeilSiegel

variable {E F H K X : Type*} [Group H] [Group K] {p : H → X} {f : E → H} {k : F → H}

/-- A section and a stabilizer family whose images cover neighborhoods give a
product parametrization covering neighborhoods in the ambient group. -/
theorem map_nhds_orbitProduct [TopologicalSpace H] [IsTopologicalGroup H]
    [Zero E] [Zero F] [TopologicalSpace E] [TopologicalSpace F]
    {S : Set H} (he : ∀ g h, p g = p h → g * h⁻¹ ∈ S)
    (hf : ContinuousAt f 0) (hp : map p (𝓝 (f 0)) ≤ map (p ∘ f) (𝓝 0))
    (hk : map k (𝓝 0) = 𝓝[S] 1) (h₀ : k 0 = 1) :
    map (fun z : F × E => k z.1 * f z.2) (𝓝 0) = 𝓝 (f 0) := by
  have hkc : ContinuousAt k 0 := by
    change map k (𝓝 0) ≤ 𝓝 (k 0)
    rw [hk,h₀]
    exact nhdsWithin_le_nhds
  have hc : ContinuousAt (fun z : F × E => k z.1 * f z.2) (0,0) :=
    (hkc.comp (f := Prod.fst) continuousAt_fst).mul (hf.comp (f := Prod.snd) continuousAt_snd)
  refine le_antisymm ?_ ?_
  · simpa only [ContinuousAt,Tendsto,h₀,one_mul,Prod.mk_zero_zero] using hc
  intro T hT
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (mem_map.mp hT)
  have hu : k '' U ∈ 𝓝[S] 1 := by rw [← hk]; exact image_mem_map hU
  obtain ⟨W,hW,hWS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  have ha : ContinuousAt (fun z : H × E => z.1 * (f z.2)⁻¹) (f 0,0) :=
    continuousAt_fst.mul (hf.comp (f := Prod.snd) continuousAt_snd).inv
  have hb : (fun z : H × E => z.1 * (f z.2)⁻¹) ⁻¹' W ∈ 𝓝 (f 0,0) :=
    ha.preimage_mem_nhds (by simpa using hW)
  obtain ⟨D,hD,V',hV',hsub'⟩ := mem_nhds_prod_iff.mp hb
  have hv := mem_map.mp (hp (image_mem_map (inter_mem hV hV')))
  apply mem_of_superset (inter_mem hD hv)
  rintro g ⟨hg,y,⟨hy,hy'⟩,heq⟩
  obtain ⟨x,hx,hxy⟩ := hWS (show g * (f y)⁻¹ ∈ W ∩ S from
    ⟨hsub' (show (g,y) ∈ D ×ˢ V' from ⟨hg,hy'⟩),he _ _ heq.symm⟩)
  have ht : k x * f y ∈ T := hsub (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)
  rwa [hxy,inv_mul_cancel_right] at ht

/-- The section needs to be injective only after projection on the chosen set.
The homomorphism may have a kernel, since the stabilizer side is a preimage. -/
theorem isOrbitRectangle_product {j : K →* H} {U : Set F} {V : Set E}
    (hj : ∀ z y, p (j z * y) = p y) (hk : ∀ z y, p (k z * y) = p y)
    (hf : InjOn (p ∘ f) V) :
    IsOrbitRectangle j p ((fun z : F × E => k z.1 * f z.2) '' (U ×ˢ V))
      (j ⁻¹' (k '' U)) ((p ∘ f) '' V) := by
  constructor
  · rintro _ ⟨⟨x,y⟩,⟨_,hy⟩,rfl⟩
    exact ⟨y,hy,(hk x (f y)).symm⟩
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨f y,rfl,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,he⟩
    change k x * f t = j z * f y at he
    have hty : t = y := hf ht hy ((hk x _).symm.trans ((congrArg p he).trans (hj z _)))
    subst t
    exact ⟨x,hx,mul_right_cancel he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨(x,y),⟨hx,hy⟩,congrArg (· * f y) he⟩

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The product norm uses the same radius in the stabilizer and the orbit. -/
theorem isOrbitRectangle_ball {j : K →* H} {r : ℝ}
    (hj : ∀ z y, p (j z * y) = p y) (hk : ∀ z y, p (k z * y) = p y)
    (hf : InjOn (p ∘ f) (ball 0 r)) :
    IsOrbitRectangle j p ((fun z : F × E => k z.1 * f z.2) '' ball 0 r)
      (j ⁻¹' (k '' ball 0 r)) ((p ∘ f) '' ball 0 r) := by
  rw [← Prod.mk_zero_zero,← ball_prod_same]
  exact isOrbitRectangle_product hj hk hf

omit [Group H] in
/-- Small chart images give measurable sets of positive finite mass. -/
theorem IsOpenBallChart.measures [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (h : IsOpenBallChart f) (μ : Measure H) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] :
    ∀ᶠ r : ℝ in 𝓝[>] 0, MeasurableSet (f '' ball 0 r) ∧ μ (f '' ball 0 r) ≠ 0 ∧
      μ (f '' ball 0 r) ≠ ∞ := by
  obtain ⟨s,hs,hs'⟩ := μ.finiteAt_nhds (f 0)
  rw [← h.nhds] at hs
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hs)
  filter_upwards [Ioo_mem_nhdsGT hε,h.balls] with r hr hball
  have hu : f '' ball 0 r ∈ 𝓝 (f 0) := by
    rw [← h.nhds]
    exact image_mem_map (ball_mem_nhds _ hr.1)
  exact ⟨hball.1.measurableSet,(μ.measure_pos_of_mem_nhds hu).ne',
    (lt_of_le_of_lt (measure_mono (image_subset_iff.mpr
      ((ball_subset_ball hr.2.le).trans hsub))) hs').ne⟩

variable [TopologicalSpace H] [MeasurableSpace X]

/-- An open chart whose small balls are orbit rectangles with a prescribed
stabilizer family and a leading volume on the projected side. -/
structure HasOrbitBallChart (j : K →* H) (p : H → X) (k : F → H) (w : F × E → H)
    (ξ : Measure X) (m : ℕ) (b : ℝ) : Prop where
  chart : IsOpenBallChart w
  rectangles : ∃ o : E → X, HasBallImageVolume o ξ m b ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsOrbitRectangle j p (w '' ball 0 r) (j ⁻¹' (k '' ball 0 r))
      (o '' ball 0 r) ∧ MeasurableSet (o '' ball 0 r)

/-- A product chart with a locally injective projected section gives orbit rectangles. -/
theorem hasOrbitBallChart_of_product {j : K →* H} {o : E → X} {ξ : Measure X} {m : ℕ} {b : ℝ}
    (hj : ∀ z y, p (j z * y) = p y) (hk : ∀ z y, p (k z * y) = p y)
    (hc : IsOpenBallChart (fun z : F × E => k z.1 * f z.2)) (he : p ∘ f = o)
    (hv : HasBallImageVolume o ξ m b) (hm : ∀ᶠ r : ℝ in 𝓝[>] 0, MeasurableSet (o '' ball 0 r))
    (hi : ∀ᶠ r : ℝ in 𝓝[>] 0, InjOn o (ball 0 r)) :
    HasOrbitBallChart j p k (fun z : F × E => k z.1 * f z.2) ξ m b := by
  subst o
  exact ⟨hc,_,hv,(hm.and hi).mono fun _ hr => ⟨isOrbitRectangle_ball hj hk hr.2,hr.1⟩⟩

end Langlands.Global.WeilSiegel
