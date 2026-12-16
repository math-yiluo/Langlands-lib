import Langlands.Global.OrbitBallRelation

/-! # Relative orbit scales from a common stabilizer density -/
noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace Langlands.Global.WeilSiegel

/-- A positive finite scale `r` dividing the coefficient `a` gives the
leading density of the stabilizer masses `D` in dimension `n`. -/
structure HasRelativeOrbitDensity (D : ℝ → ℝ≥0∞) (n : ℕ) (a : ℝ) (r : ℝ≥0∞) : Prop where
  nonzero : r.toReal ≠ 0
  limit : Tendsto (fun x => (D x).toReal / x ^ n) (𝓝[>] 0) (𝓝 (a / r.toReal))

/-- Matching the coefficient and stabilizer masses suffices to match the scales. -/
theorem HasRelativeOrbitDensity.unique {D : ℝ → ℝ≥0∞} {n : ℕ} {a : ℝ} {r s : ℝ≥0∞}
    (h : HasRelativeOrbitDensity D n a r) (h' : HasRelativeOrbitDensity D n a s)
    (ha : a ≠ 0) : r = s := by
  have he := (div_eq_div_iff h.nonzero h'.nonzero).mp (tendsto_nhds_unique h.limit h'.limit)
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.toReal_ne_zero.mp h.nonzero).2
    (ENNReal.toReal_ne_zero.mp h'.nonzero).2).mp (mul_left_cancel₀ ha he.symm)

variable {E F G H Y K L H' X X' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [Group H] [Group H'] [Group K] [Group L]
    [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace K] [MeasurableSpace L]
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [TopologicalSpace H] [OpensMeasurableSpace H]
    {μ : Measure H} {μ' : Measure H'} {κ : Measure K} {κ' : Measure L}
    {ξ ζ : Measure X} {ν ω : Measure X'} {η : Measure Y}
    [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] [SFinite μ'] [SFinite ν] [SFinite ω]
    {j : K →* H} {l : K →* H'} {j' : L →* H} {l' : L →* H'}
    {p p' : H → X} {q q' : H' → X'} {k k' : F → H} {f g : F × E → H}
    {m n : ℕ} {a b d : ℝ} {s t z : ℝ≥0∞}

private theorem relative_density_eq {x y : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (hy : y ≠ 0)
    (hs : s.toReal ≠ 0) (ht : t.toReal ≠ 0) :
    a * (z.toReal * x / (d * y)) / (s / t).toReal =
      (a * z.toReal * (b * x) / s.toReal) * t.toReal / (d * b * y) := by
  rw [ENNReal.toReal_div]
  field_simp

/-- Transfer between two real charts with the same first-order norm and
attach a fixed subgroup to both. The first stabilizer has a known real
chart and a finite-place factor `z`. The second has cylinder masses `D`.
Only the ratio `d` of the two real projected coefficients remains. -/
theorem HasOrbitBallChart.transfer_stabilizer
    (hf : HasOrbitBallChart j p k f ξ m b) (hg : HasOrbitBallChart j' p' k' g ζ m (d*b))
    (he : map f (𝓝 0) = map g (𝓝 0)) {u : H → G} (hfu : HasChartNorm f u) (hgu : HasChartNorm g u)
    (hs : HasUniformOrbitScale (j.prod l) (Prod.map p q) (μ.prod μ') κ (ξ.prod ν) s)
    (ht : HasUniformOrbitScale (j'.prod l') (Prod.map p' q') (μ.prod μ') κ' (ζ.prod ω) t)
    (C : Subgroup H') (hC : MeasurableSet (C : Set H')) (hμ : μ' C ≠ ∞)
    (hq : MeasurableSet (q '' C)) (hq' : MeasurableSet (q' '' C))
    (hb : b ≠ 0) (hd : d ≠ 0) (hω : (ω (q' '' C)).toReal ≠ 0)
    {v : F → Y} (hv : HasBallImageVolume v η n a)
    (hz : ∀ r, κ ((j ⁻¹' (k '' ball 0 r)) ∩ l ⁻¹' C) = η (v '' ball 0 r) * z)
    {D : ℝ → ℝ≥0∞} (hD : ∀ r, κ' ((j' ⁻¹' (k' '' ball 0 r)) ∩ l' ⁻¹' C) = D r) :
    HasRelativeOrbitDensity D n (a * (z.toReal * (ν (q '' C)).toReal /
      (d * (ω (q' '' C)).toReal))) (s/t) := by
  have h := hf.relation hs C hC hq hμ
  have h' := hg.relation ht C hC hq' hμ
  simp only [hz] at h
  simp only [hD] at h'
  have hs₀ := ENNReal.toReal_ne_zero.mpr ⟨h.ne_zero,h.ne_top⟩
  have ht₀ := ENNReal.toReal_ne_zero.mpr ⟨h'.ne_zero,h'.ne_top⟩
  have hw : HasBallImageVolume f (μ' C • μ) (n+m)
      (a * z.toReal * (b * (ν (q '' C)).toReal) / s.toReal) := by
    apply h.ambient
    apply (hv.2.mul_const z.toReal).congr'
    filter_upwards with r
    rw [measureReal_def,ENNReal.toReal_mul,div_mul_eq_mul_div]
  refine ⟨by rw [ENNReal.toReal_div]; exact div_ne_zero hs₀ ht₀,?_⟩
  rw [relative_density_eq hb hd hω hs₀ ht₀]
  exact h'.stabilizer (mul_ne_zero (mul_ne_zero hd hb) hω) (hw.transfer hfu hgu he)

end Langlands.Global.WeilSiegel
