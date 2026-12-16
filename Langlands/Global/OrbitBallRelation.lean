import Langlands.Global.UniformOrbitScale
import Langlands.Global.OrbitProductChart
import Langlands.Global.ChartBallVolume

/-! # Recovering a stabilizer density from shrinking rectangles -/
noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace Langlands.Global.WeilSiegel

variable {E F H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace H] {η : Measure H} {w : E → H} {D : ℝ → ℝ≥0∞} {n m : ℕ}
  {a b : ℝ} {s : ℝ≥0∞}

/-- The relation between the ambient and stabilizer masses on shrinking
rectangles, with the projected leading volume specified. -/
structure HasOrbitBallRelation (w : E → H) (η : Measure H) (D : ℝ → ℝ≥0∞)
    (m : ℕ) (b : ℝ) (s : ℝ≥0∞) : Prop where
  ne_zero : s ≠ 0
  ne_top : s ≠ ∞
  volume : ∃ V : ℝ → ℝ≥0∞, Tendsto (fun r => (V r).toReal / r ^ m) (𝓝[>] 0) (𝓝 b) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, η (w '' ball 0 r) ≠ ∞ ∧ D r * V r = η (w '' ball 0 r) * s

private theorem normalized_mul {u v t : ℝ≥0∞} (h : u * v = t * s) (r : ℝ) (n m : ℕ) :
    u.toReal / r ^ n * (v.toReal / r ^ m) = t.toReal / r ^ (n+m) * s.toReal := by
  rw [div_mul_div_comm,← ENNReal.toReal_mul,h,ENNReal.toReal_mul,pow_add,div_mul_eq_mul_div]

/-- Multiply the stabilizer and projected densities and divide by the scale. -/
theorem HasOrbitBallRelation.ambient (h : HasOrbitBallRelation w η D m b s)
    (hd : Tendsto (fun r => (D r).toReal / r ^ n) (𝓝[>] 0) (𝓝 a)) :
    HasBallImageVolume w η (n+m) (a*b / s.toReal) := by
  obtain ⟨V,hV,hR⟩ := h.volume
  refine ⟨hR.mono fun _ hr => hr.1, ((hd.mul hV).div_const s.toReal).congr' ?_⟩
  filter_upwards [hR] with r hr
  rw [normalized_mul hr.2, mul_div_cancel_right₀ _ (ENNReal.toReal_ne_zero.mpr ⟨h.ne_zero,h.ne_top⟩)]
  rfl

/-- If the projected coefficient is nonzero, the ambient coefficient
determines the stabilizer density. -/
theorem HasOrbitBallRelation.stabilizer (h : HasOrbitBallRelation w η D m b s)
    (hb : b ≠ 0) (hw : HasBallImageVolume w η (n+m) a) :
    Tendsto (fun r => (D r).toReal / r ^ n) (𝓝[>] 0) (𝓝 (a*s.toReal / b)) := by
  obtain ⟨V,hV,hR⟩ := h.volume
  apply ((hw.2.mul_const s.toReal).div hV hb).congr'
  filter_upwards [hR,hV.eventually (isOpen_ne.mem_nhds hb)] with r hr hv
  exact (div_eq_iff hv).mpr (normalized_mul hr.2 r n m).symm

section Product
variable {K X H' X' : Type*} [Group H] [Group H'] [Group K] [MeasurableSpace K]
    [MeasurableSpace X] [MeasurableSpace H'] [MeasurableSpace X']
    [TopologicalSpace H] [OpensMeasurableSpace H]
    {j : K →* H} {p : H → X} {l : K →* H'} {q : H' → X'}
    {μ : Measure H} {μ' : Measure H'} {κ : Measure K} {ξ : Measure X} {ξ' : Measure X'}
    [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] [SFinite μ'] [SFinite ξ']

/-- Attach a fixed subgroup at the second factor of an orbit chart. -/
theorem HasOrbitBallChart.relation {k : F → H} {f : F × E → H}
    (hc : HasOrbitBallChart j p k f ξ m b)
    (hs : HasUniformOrbitScale (j.prod l) (Prod.map p q) (μ.prod μ') κ (ξ.prod ξ') s)
    (C : Subgroup H') (hC : MeasurableSet (C : Set H')) (hq : MeasurableSet (q '' C))
    (hμ : μ' C ≠ ∞) :
    HasOrbitBallRelation f (μ' C • μ) (fun r => κ ((j ⁻¹' (k '' ball 0 r)) ∩ l ⁻¹' C))
      m (b * (ξ' (q '' C)).toReal) s := by
  obtain ⟨o,ho,hr⟩ := hc.rectangles
  refine ⟨hs.witness.1,hs.witness.2.1,fun r => ξ (o '' ball 0 r) * ξ' (q '' C),?_,?_⟩
  · apply (ho.2.mul_const (ξ' (q '' C)).toReal).congr'
    filter_upwards with r
    rw [measureReal_def,div_mul_eq_mul_div,ENNReal.toReal_mul]
  · filter_upwards [hr,hc.chart.measures μ] with r h hR
    have he := hs.mass (h.1.prod_subgroup l q C) (hR.1.prod hC) (h.2.prod hq)
    rw [Measure.prod_prod,Measure.prod_prod] at he
    rw [Measure.smul_apply,smul_eq_mul,mul_comm (μ' C)]
    exact ⟨ENNReal.mul_ne_top hR.2.2 hμ,he⟩

end Product
end Langlands.Global.WeilSiegel
