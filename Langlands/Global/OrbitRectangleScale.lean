import Langlands.Global.OrbitRectangleExistence

/-! # Ratios of product mass to ambient mass on orbit rectangles -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [Group K]
    {H' X' : Type*} [Group H']

/-- At the second factor a subgroup can serve as the entire ambient side.
No product decomposition of the stabilizer is needed. -/
theorem IsOrbitRectangle.prod_subgroup {j : K →* H} {p : H → X}
    {R : Set H} {E : Set K} {O : Set X} (h : IsOrbitRectangle j p R E O)
    (l : K →* H') (q : H' → X') (C : Subgroup H') :
    IsOrbitRectangle (j.prod l) (Prod.map p q) (R ×ˢ (C : Set H'))
      (E ∩ l ⁻¹' C) (O ×ˢ (q '' C)) := by
  constructor
  · exact fun g hg => ⟨h.1 hg.1,g.2,hg.2,rfl⟩
  · rintro ⟨x,z⟩ ⟨hx,y,hy,rfl⟩
    obtain ⟨g,hg,he⟩ := h.2 x hx
    refine ⟨(g,y),Prod.ext hg rfl,fun k => ?_⟩
    change (j k * g ∈ R ∧ l k * y ∈ C) ↔ k ∈ E ∧ l k ∈ C
    exact and_congr (he k) (C.mul_mem_cancel_right hy)

variable [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace X]
    (j : K →* H) (p : H → X) (μ : Measure H) (κ : Measure K) (ξ : Measure X)

/-- A positive finite factor by which the ambient mass of one measurable
orbit rectangle must be multiplied to obtain its product mass. -/
def HasOrbitRectangleScale (r : ℝ≥0∞) : Prop :=
  r ≠ 0 ∧ r ≠ ∞ ∧ ∃ (R : Set H) (E : Set K) (O : Set X),
    IsOrbitRectangle j p R E O ∧ MeasurableSet R ∧ MeasurableSet O ∧
    μ R ≠ 0 ∧ μ R ≠ ∞ ∧ κ E * ξ O = μ R * r

variable {j p μ κ ξ} {r s : ℝ≥0∞}

theorem IsOrbitRectangle.hasScale {R : Set H} {E : Set K} {O : Set X}
    (h : IsOrbitRectangle j p R E O) (hR : MeasurableSet R) (hO : MeasurableSet O)
    (h₀ : μ R ≠ 0) (h₁ : μ R ≠ ∞) (h₂ : κ E * ξ O ≠ 0) (h₃ : κ E * ξ O ≠ ∞) :
    HasOrbitRectangleScale j p μ κ ξ ((κ E * ξ O) / μ R) :=
  ⟨ENNReal.div_ne_zero.mpr ⟨h₂,h₁⟩,ENNReal.div_ne_top h₃ h₀,
    R,E,O,h,hR,hO,h₀,h₁,(ENNReal.mul_div_cancel h₀ h₁).symm⟩

/-- Transfer a rectangle mass identity to a covolume ratio. -/
theorem HasOrbitRectangleScale.mass_eq (hr : HasOrbitRectangleScale j p μ κ ξ r)
    {v w : ℝ≥0∞}
    (h : ∀ {R : Set H} {E : Set K} {O : Set X}, IsOrbitRectangle j p R E O →
      MeasurableSet R → MeasurableSet O → μ R ≠ 0 → μ R ≠ ∞ →
      κ E * ξ O ≠ 0 → κ E * ξ O ≠ ∞ → μ R * v = w * (κ E * ξ O)) :
    v = w * r := by
  obtain ⟨hr₀,hr₁,R,E,O,hq,hR,hO,h₀,h₁,he⟩ := hr
  have hm := h hq hR hO h₀ h₁ (he.symm ▸ mul_ne_zero h₀ hr₀)
    (he.symm ▸ ENNReal.mul_ne_top h₁ hr₁)
  rw [he,mul_left_comm w] at hm
  exact (ENNReal.mul_right_inj h₀ h₁).mp hm

/-- With a fixed subgroup in the second factor, calculate the scale from a
rectangle in the first factor and the mass of its restricted stabilizer side. -/
theorem IsOrbitRectangle.hasScale_prod_subgroup [MeasurableSpace H'] [MeasurableSpace X']
    (l : K →* H') (q : H' → X') (C : Subgroup H')
    {R : Set H} {E : Set K} {O : Set X} (h : IsOrbitRectangle j p R E O)
    (hR : MeasurableSet R) (hO : MeasurableSet O) (hC : MeasurableSet (C : Set H'))
    (hq : MeasurableSet (q '' C)) {μ' : Measure H'} {ξ' : Measure X'} [SFinite μ'] [SFinite ξ']
    (h₀ : μ R * μ' C ≠ 0) (h₁ : μ R * μ' C ≠ ∞)
    (h₂ : κ (E ∩ l ⁻¹' C) * (ξ O * ξ' (q '' C)) ≠ 0)
    (h₃ : κ (E ∩ l ⁻¹' C) * (ξ O * ξ' (q '' C)) ≠ ∞) :
    HasOrbitRectangleScale (j.prod l) (Prod.map p q) (μ.prod μ') κ (ξ.prod ξ')
      ((κ (E ∩ l ⁻¹' C) * (ξ O * ξ' (q '' C))) / (μ R * μ' C)) := by
  have hr := (h.prod_subgroup l q C).hasScale (μ := μ.prod μ') (κ := κ) (ξ := ξ.prod ξ')
    (hR.prod hC) (hO.prod hq) (by rwa [prod_prod]) (by rwa [prod_prod])
    (by rwa [prod_prod]) (by rwa [prod_prod])
  simpa only [prod_prod] using hr

end Langlands.Global.WeilSiegel
