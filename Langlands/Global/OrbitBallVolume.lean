import Langlands.Global.OrbitRectangleScale
import Langlands.Global.ChartBallVolume

/-! # Comparing orbit scales by shrinking rectangles -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace Langlands.Global.WeilSiegel

variable {H K X Y E : Type*} [Group H] [Group K] [MeasurableSpace H] [MeasurableSpace K]
  [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
  (j : K →* H) (p : H → X) (μ : Measure H) (κ : Measure K) (ξ : Measure X)

/-- Scales realized by positive finite product masses with a given leading
coefficient, relative to the volumes of balls in a parameter chart. -/
def HasOrbitBallVolume (f : E → Y) (η : Measure Y) (n : ℕ) (a : ℝ) : Prop :=
  ∃ V : ℝ → ℝ≥0∞, Tendsto (fun r => (V r).toReal / r ^ n) (𝓝[>] 0) (𝓝 a) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, η (f '' ball 0 r) ≠ 0 ∧ η (f '' ball 0 r) ≠ ∞ ∧
      HasOrbitRectangleScale j p μ κ ξ (V r / η (f '' ball 0 r))

variable {j p μ κ ξ} {f : E → Y} {η : Measure Y} {n : ℕ} {a b : ℝ}

/-- Uniqueness of the orbit scale determines a leading coefficient for
the ambient chart, without an independent normalization of ambient Haar. -/
theorem HasOrbitBallVolume.exists_scale (h : HasOrbitBallVolume j p μ κ ξ f η n a)
    (hu : ∀ r s, HasOrbitRectangleScale j p μ κ ξ r → HasOrbitRectangleScale j p μ κ ξ s → r = s) :
    ∃ s, HasOrbitRectangleScale j p μ κ ξ s ∧ HasBallImageVolume f η n (a / s.toReal) := by
  obtain ⟨V,hV,hr⟩ := h
  obtain ⟨r₀,_,_,hs⟩ := hr.exists
  refine ⟨_,hs,hr.mono fun _ h' => h'.2.1,?_⟩
  apply (hV.div_const _).congr'
  filter_upwards [hr] with r hr
  obtain ⟨h₀,h₁,hq⟩ := hr
  have he := hu _ _ hq hs
  have hm := ENNReal.div_mul_cancel h₀ h₁ (b := V r)
  rw [he] at hm
  have hn := ENNReal.toReal_ne_zero.mpr ⟨hs.1,hs.2.1⟩
  rw [← hm,ENNReal.toReal_mul,measureReal_def,div_right_comm,mul_div_cancel_left₀ _ hn]

variable {K' X' F G : Type*} [Group K'] [MeasurableSpace K'] [MeasurableSpace X']
    [NormedAddCommGroup F] [NormedAddCommGroup G] {g : F → Y} {q : Y → G}
    {j' : K' →* H} {p' : H → X'} {κ' : Measure K'} {ξ' : Measure X'}

/-- In charts with common first-order norms the relative scale is the ratio
of the two leading coefficients of product masses. -/
theorem HasOrbitBallVolume.relative_scale (h : HasOrbitBallVolume j p μ κ ξ f η n a)
    (h' : HasOrbitBallVolume j' p' μ κ' ξ' g η n b) (hb : b ≠ 0)
    (hf : HasChartNorm f q) (hg : HasChartNorm g q) (he : map f (𝓝 0) = map g (𝓝 0))
    (hu : ∀ r s, HasOrbitRectangleScale j p μ κ ξ r → HasOrbitRectangleScale j p μ κ ξ s → r = s)
    (hu' : ∀ r s, HasOrbitRectangleScale j' p' μ κ' ξ' r → HasOrbitRectangleScale j' p' μ κ' ξ' s → r = s) :
    ∃ s, HasOrbitRectangleScale j p μ κ ξ (s * ENNReal.ofReal (a / b)) ∧
      HasOrbitRectangleScale j' p' μ κ' ξ' s := by
  obtain ⟨r,hr,hR⟩ := h.exists_scale hu
  obtain ⟨s,hs,hS⟩ := h'.exists_scale hu'
  have hr₀ := ENNReal.toReal_ne_zero.mpr ⟨hr.1,hr.2.1⟩
  have hs₀ := ENNReal.toReal_ne_zero.mpr ⟨hs.1,hs.2.1⟩
  have heq := tendsto_nhds_unique (hR.transfer hf hg he).2 hS.2
  have hratio : a / b = r.toReal / s.toReal := by
    apply (div_eq_div_iff hb hs₀).mpr
    rw [mul_comm r.toReal]
    exact (div_eq_div_iff hr₀ hs₀).mp heq
  refine ⟨s,?_,hs⟩
  rw [hratio,ENNReal.ofReal_div_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg hs₀.symm),
    ENNReal.ofReal_toReal hr.2.1,ENNReal.ofReal_toReal hs.2.1,ENNReal.mul_div_cancel hs.1 hs.2.1]
  exact hr

/-- A fixed finite positive ambient covolume in the rectangle formula
forces uniqueness of the rectangle scale. -/
theorem HasOrbitRectangleScale.unique_of_mass {v w : ℝ≥0∞} (hw₀ : w ≠ 0) (hw₁ : w ≠ ∞)
    (h : ∀ {R : Set H} {D : Set K} {O : Set X}, IsOrbitRectangle j p R D O →
      MeasurableSet R → MeasurableSet O → μ R ≠ 0 → μ R ≠ ∞ →
      κ D * ξ O ≠ 0 → κ D * ξ O ≠ ∞ → μ R * v = w * (κ D * ξ O))
    (r s : ℝ≥0∞) (hr : HasOrbitRectangleScale j p μ κ ξ r)
    (hs : HasOrbitRectangleScale j p μ κ ξ s) : r = s :=
  (ENNReal.mul_right_inj hw₀ hw₁).mp ((hr.mass_eq h).symm.trans (hs.mass_eq h))

section Product
variable {H' : Type*} [Group H'] [MeasurableSpace H']

/-- Combine a varying rectangle in the first factor with a fixed subgroup in
the second. The stabilizer sides need only have prescribed masses after
intersection with the inverse image of the subgroup. -/
theorem hasOrbitBallVolume_prod_subgroup (l : K →* H') (p' : H' → X') (C : Subgroup H')
    {μ' : Measure H'} [SFinite μ'] [SFinite ξ']
    (hC : MeasurableSet (C : Set H')) (hp : MeasurableSet (p' '' C))
    {d : E → Y} {o : F → X} {w : E × F → H} {m : ℕ} {u : ℝ≥0∞}
    (hd : HasBallImageVolume d η n a) (ho : HasBallImageVolume o ξ m b)
    (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) (hu' : u ≠ ∞)
    (hx : ξ' (p' '' C) ≠ 0) (hx' : ξ' (p' '' C) ≠ ∞)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ D : Set K, IsOrbitRectangle j p (w '' ball 0 r) D (o '' ball 0 r) ∧
      MeasurableSet (w '' ball 0 r) ∧ MeasurableSet (o '' ball 0 r) ∧
      μ (w '' ball 0 r) * μ' C ≠ 0 ∧ μ (w '' ball 0 r) * μ' C ≠ ∞ ∧
      κ (D ∩ l ⁻¹' C) = η (d '' ball 0 r) * u) :
    HasOrbitBallVolume (j.prod l) (Prod.map p p') (μ.prod μ') κ (ξ.prod ξ') w
      (μ' C • μ) (n + m) ((a * b) * (u * ξ' (p' '' C)).toReal) := by
  let V := fun r : ℝ => (η (d '' ball 0 r) * u) * (ξ (o '' ball 0 r) * ξ' (p' '' C))
  refine ⟨V,?_,?_⟩
  · apply ((hd.2.mul ho.2).mul_const (u * ξ' (p' '' C)).toReal).congr'
    filter_upwards with r
    simp only [V,measureReal_def,ENNReal.toReal_mul,pow_add,div_mul_div_comm]
    ring
  · filter_upwards [h,hd.1,ho.1,hd.2.eventually (lt_mem_nhds ha),ho.2.eventually (lt_mem_nhds hb)]
      with r hr hdf hof hdp hop
    obtain ⟨D,hq,hR,hO,h₀,h₁,hD⟩ := hr
    have hd₀ : η (d '' ball 0 r) ≠ 0 := by
      intro he
      simp [measureReal_def,he] at hdp
    have ho₀ : ξ (o '' ball 0 r) ≠ 0 := by
      intro he
      simp [measureReal_def,he] at hop
    have h₂ : V r ≠ 0 := mul_ne_zero (mul_ne_zero hd₀ hu) (mul_ne_zero ho₀ hx)
    have h₃ : V r ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hdf hu')
      (ENNReal.mul_ne_top hof hx')
    rw [Measure.smul_apply,smul_eq_mul,mul_comm (μ' C)]
    refine ⟨h₀,h₁,?_⟩
    unfold V at *
    rw [← hD] at h₂ h₃ ⊢
    exact hq.hasScale_prod_subgroup l p' C hR hO hC hp h₀ h₁ h₂ h₃

end Product

end Langlands.Global.WeilSiegel
