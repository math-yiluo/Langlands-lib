import Langlands.Global.ChartBallVolume
import Mathlib.MeasureTheory.Measure.Regular

/-! # Comparing leading volumes normal to a common family of points -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal
namespace Langlands.Global.WeilSiegel

variable {E F P H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace P] [TopologicalSpace H] {w : P → H} {p₀ : P} {q : H → ℝ}
    {f : E × P → H} {g : F × P → H}

/-- A chart through a family `w` with a common observation of the size of the
transverse parameter. Only the estimate near one member of the family is needed. -/
structure IsTubeChart (w : P → H) (p₀ : P) (q : H → ℝ) (f : E × P → H) : Prop where
  center : ∀ p, f (0,p) = w p
  nhds : ∀ p, map f (𝓝 (0,p)) = 𝓝 (w p)
  estimate : ∀ δ : ℝ, 0 < δ → ∀ᶠ z in 𝓝 ((0:E),p₀), |q (f z) - ‖z.1‖| ≤ δ * ‖z.1‖

/-- Shrink only the transverse variable to zero. -/
def chartTube (f : E × P → H) (U : Set P) (r : ℝ) : Set H :=
  f '' (ball 0 r ×ˢ U)

private theorem tube_interior (hg : IsTubeChart w p₀ q g) {U : Set P}
    (hU : IsOpen U) {r : ℝ} (hr : 0 < r) {p : P} (hp : p ∈ U) :
    w p ∈ interior (chartTube g U r) := by
  rw [mem_interior_iff_mem_nhds,← hg.nhds]
  exact image_mem_map (prod_mem_nhds (ball_mem_nhds _ hr) (hU.mem_nhds hp))

private theorem tube_small (hf : IsTubeChart w p₀ q f) {K : Set P} (hK : IsCompact K)
    {A : Set H} (ha : ∀ p ∈ K, w p ∈ interior A) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, chartTube f K r ⊆ A := by
  have hs : ({0} : Set E) ×ˢ K ⊆ interior (f ⁻¹' A) := by
    rintro ⟨x,p⟩ ⟨hx,hp⟩
    obtain rfl : x = 0 := hx
    rw [mem_interior_iff_mem_nhds]
    exact mem_map.mp ((hf.nhds p).symm ▸ (mem_interior_iff_mem_nhds.mp (ha p hp)) :
      A ∈ map f (𝓝 (0,p)))
  obtain ⟨U,V,hu,_,h0,hv,h⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hs
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton _)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr
  exact image_subset_iff.mpr ((prod_mono ((ball_subset_ball (le_of_lt hr)).trans he) hv).trans
    (h.trans interior_subset))

/-- For each enlargement factor, one open parameter neighborhood works for
all compact subsets, with the radius threshold allowed to depend on the subset. -/
theorem IsTubeChart.eventually_subset [LocallyCompactSpace P] [T2Space P]
    (hf : IsTubeChart w p₀ q f) (hg : IsTubeChart w p₀ q g) {c : ℝ} (hc : 1 < c) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ IsCompact (closure U) ∧
      ∀ K ⊆ U, IsCompact K → ∀ᶠ r : ℝ in 𝓝[>] 0, chartTube f K r ⊆ chartTube g U (c*r) := by
  let δ := (c-1)/(c+1)
  have hcp : 0 < c+1 := by linarith
  have hδ : 0 < δ := div_pos (by linarith) hcp
  have hδ' : δ < 1 := (div_lt_one hcp).mpr (by linarith)
  have heq : 1+δ = (1-δ)*c := by
    have := div_mul_cancel₀ (c-1) hcp.ne'
    unfold δ
    linarith
  obtain ⟨V,hV,A,hA,h⟩ := mem_nhds_prod_iff.mp (hf.estimate δ hδ)
  obtain ⟨W,hW,B,hB,h'⟩ := mem_nhds_prod_iff.mp (hg.estimate δ hδ)
  obtain ⟨C,hC,h0,hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hA hB))
  let U := interior C
  have hu : U ⊆ A ∩ B := interior_subset.trans (hs.trans interior_subset)
  refine ⟨U,isOpen_interior,h0,hC.closure_of_subset interior_subset,?_⟩
  intro K hK hk
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨η,hη,hz⟩ := Metric.mem_nhds_iff.mp hW
  have ht := tube_small hf hk (A := chartTube g U η)
    (fun _ hp => tube_interior hg isOpen_interior hη (hK hp))
  filter_upwards [ht,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr hr'
  rintro _ ⟨⟨x,p⟩,⟨hx,hp⟩,rfl⟩
  obtain ⟨⟨y,t⟩,⟨hy,ht⟩,he'⟩ := hr ⟨(x,p),⟨hx,hp⟩,rfl⟩
  have h₁ : |q (f (x,p)) - ‖x‖| ≤ δ * ‖x‖ :=
    h (a := (x,p)) ⟨he (ball_subset_ball (le_of_lt hr') hx),(hu (hK hp)).1⟩
  have h₂ : |q (g (y,t)) - ‖y‖| ≤ δ * ‖y‖ := h' (a := (y,t)) ⟨hz hy,(hu ht).2⟩
  refine ⟨(y,t),⟨?_,ht⟩,he'⟩
  rw [he'] at h₂
  rw [mem_ball,dist_zero_right] at hx ⊢
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hδ'.le)
  calc
    _ ≤ q (f (x,p)) := by linarith [(abs_le.mp h₂).1]
    _ ≤ (1+δ)*‖x‖ := by linarith [(abs_le.mp h₁).2]
    _ < (1+δ)*r := mul_lt_mul_of_pos_left hx (by linarith)
    _ = _ := by rw [heq,mul_assoc]

variable [MeasurableSpace P] [MeasurableSpace H] {μ : Measure H} {ν : Measure P}
    {a b : ℝ} {n : ℕ}

/-- The leading coefficient of a tube scales by the measure of the parameter set. -/
def HasTubeVolume (f : E × P → H) (μ : Measure H) (ν : Measure P) (n : ℕ) (a : ℝ) : Prop :=
  ∀ U : Set P, (IsOpen U ∨ IsCompact U) → IsCompact (closure U) →
    (∀ᶠ r : ℝ in 𝓝[>] 0, μ (chartTube f U r) ≠ ∞) ∧
    Tendsto (fun r : ℝ => μ.real (chartTube f U r) / r^n) (𝓝[>] 0) (𝓝 (a * ν.real U))

omit [TopologicalSpace H] in
private theorem scaled_tube (h : HasTubeVolume g μ ν n b) {U : Set P}
    (ho : IsOpen U) (hu : IsCompact (closure U)) {c : ℝ} (hc : 0 < c) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, μ (chartTube g U (c*r)) ≠ ∞) ∧
    Tendsto (fun r : ℝ => μ.real (chartTube g U (c*r)) / r^n) (𝓝[>] 0)
      (𝓝 (b * c^n * ν.real U)) := by
  have ht : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := c)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hc hr
  obtain ⟨h₁,h₂⟩ := h U (.inl ho) hu
  refine ⟨ht.eventually h₁,?_⟩
  rw [mul_right_comm]
  apply ((h₂.comp ht).mul_const (c^n)).congr'
  filter_upwards with r
  change μ.real (chartTube g U (c*r)) / (c*r)^n * c^n = _
  rw [mul_pow,mul_comm (c^n),← div_div,div_mul_cancel₀ _ (pow_ne_zero n hc.ne')]

variable [LocallyCompactSpace P] [T2Space P] [ν.Regular] [ν.IsOpenPosMeasure]

theorem HasTubeVolume.le (hf : HasTubeVolume f μ ν n a) (hg : HasTubeVolume g μ ν n b)
    (cf : IsTubeChart w p₀ q f) (cg : IsTubeChart w p₀ q g) (ha : 0 < a) (hb : 0 < b) :
    a ≤ b := by
  have hl : Tendsto (fun c : ℝ => b*c^n) (𝓝[>] 1) (𝓝 b) := by
    simpa [ContinuousWithinAt] using (show ContinuousAt (fun c : ℝ => b*c^n) 1 by fun_prop).continuousWithinAt (s := Ioi 1)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : 1 < c := hc
  have hc₀ : 0 < c := by linarith
  obtain ⟨U,ho,hp,hu,he⟩ := cf.eventually_subset cg hc'
  have hfin : ν U ≠ ∞ := (measure_mono subset_closure).trans_lt hu.measure_lt_top |>.ne
  have hpos : 0 < ν.real U := ENNReal.toReal_pos (ho.measure_pos ν ⟨_,hp⟩).ne' hfin
  obtain ⟨hfinite,hlim⟩ := scaled_tube hg ho hu hc₀
  by_contra! hlt
  have ht : 0 ≤ b*c^n*ν.real U / a := by positivity
  have hlt' : b*c^n*ν.real U / a < ν.real U := by
    rw [div_lt_iff₀ ha,mul_comm (ν.real U)]
    exact mul_lt_mul_of_pos_right hlt hpos
  obtain ⟨K,hK,hk,hm⟩ := ho.exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal ht hfin).mpr hlt')
  have hl' := (hf K (.inr hk) hk.closure).2
  have hle : a * ν.real K ≤ b*c^n*ν.real U := by
    apply le_of_tendsto_of_tendsto hl' hlim
    filter_upwards [he K hK hk,hfinite,self_mem_nhdsWithin] with r hr htop hpos'
    exact div_le_div_of_nonneg_right (measureReal_mono hr htop) (pow_nonneg (le_of_lt hpos') n)
  have hgt := (div_lt_iff₀ ha).mp ((ENNReal.ofReal_lt_iff_lt_toReal ht hk.measure_lt_top.ne).mp hm)
  exact hgt.not_ge (by rwa [mul_comm a] at hle)

/-- Equality needs neither a norm on the parameter family nor a formula for
the derivative of the transition along it. -/
theorem HasTubeVolume.eq (hf : HasTubeVolume f μ ν n a) (hg : HasTubeVolume g μ ν n b)
    (cf : IsTubeChart w p₀ q f) (cg : IsTubeChart w p₀ q g) (ha : 0 < a) (hb : 0 < b) :
    a = b := le_antisymm (hf.le hg cf cg ha hb) (hg.le hf cg cf hb ha)

end Langlands.Global.WeilSiegel
