import Langlands.Global.FiberTransport

/-! # Comparing continuous fiber measures in compact open charts -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

open MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported NNReal

namespace Langlands.Global.WeilSiegel

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]

/-- On the compact open region `U`, the maps `F` and `p` intertwine the level maps
and transport the restricted source measure and the level measure with known factors. -/
structure IsFiberChart (q : X → Y) (μ : Measure X) (ρ : Measure Y) (U : Set X)
    (F : X → X) (p : Y ≃ₜ Y) (Q : X → Y) (ω : Measure X) (κ : Measure Y) (m n : ℝ≥0) : Prop where
  compact : IsCompact U
  openSet : IsOpen U
  continuous : Continuous F
  intertwines : ∀ x ∈ U, Q (F x) = p (q x)
  source : (μ.restrict U).map F = m • ω
  base : ρ.map p = n • κ
  ne_zero : m ≠ 0

namespace IsFiberChart

variable [BorelSpace X] [T2Space X] [BorelSpace Y] [T2Space Y]
    {q Q : X → Y} {μ ω : Measure X} {ρ κ : Measure Y} {U : Set X} {F : X → X}
    {p : Y ≃ₜ Y} {m n : ℝ≥0} {ν : Y → Measure X}
    (h : IsFiberChart q μ ρ U F p Q ω κ m n)
include h

omit [T2Space X] [T2Space Y] in
/-- A further measure preserving coordinate change leaves the two scale factors fixed. -/
theorem postcomp {Q' : X → Y} {T : X → X} {L : Y ≃ₜ Y}
    (hc : Continuous T) (ht : MeasurePreserving T ω ω) (hl : MeasurePreserving L κ κ)
    (he : ∀ x, Q' (T x) = L (Q x)) :
    IsFiberChart q μ ρ U (T ∘ F) (p.trans L) Q' ω κ m n where
  compact := h.compact
  openSet := h.openSet
  continuous := hc.comp h.continuous
  intertwines x hx := by rw [Function.comp_apply,he,h.intertwines x hx]; rfl
  source := by rw [← map_map ht.measurable h.continuous.measurable,h.source,
    Measure.map_smul,ht.map_eq]; exact ht.measurable.aemeasurable
  base := by
    change ρ.map (L ∘ p) = _
    rw [← map_map hl.measurable p.continuous.measurable,h.base,Measure.map_smul,hl.map_eq]; exact hl.measurable.aemeasurable
  ne_zero := h.ne_zero

/-- Test densities in the common coordinates, with the evaluation given in terms
of the original disintegration. -/
theorem density (hd : HasContinuousFiberDensity q μ ρ ν) (hq : Continuous q)
    (hQ : Continuous Q) (f : C_c(X, ℝ)) :
    ∃ D : C_c(Y, ℝ), IsRealTestDensity Q ω κ f D ∧
      ∀ y, D (p y) = ∫ x, f x ∂((n/m) • ((ν y).restrict U).map F) := by
  have hu : IsClopen U := ⟨h.compact.isClosed,h.openSet⟩
  let g : C_c(X, ℝ) := ⟨⟨U.indicator (f ∘ F),hu.continuous_indicator
    (f.continuous.comp h.continuous)⟩,HasCompactSupport.of_support_subset_isCompact
      h.compact support_indicator_subset⟩
  let D := hd.realDensity hq g
  let E : C_c(Y, ℝ) := ⟨⟨D ∘ p.symm,D.continuous.comp p.symm.continuous⟩,
    D.hasCompactSupport.comp_homeomorph p.symm⟩
  refine ⟨((n / m : ℝ≥0) : ℝ) • E,?_,?_⟩
  · intro k hk
    have ha : (m : ℝ) * (∫ x, f x * k (Q x) ∂ω) = ∫ x, g x * k (p (q x)) ∂μ := by
      have ha := integral_map (μ := μ.restrict U) h.continuous.measurable.aemeasurable
        (f.continuous.mul (hk.comp hQ)).aestronglyMeasurable
      rw [h.source,integral_smul_nnreal_measure] at ha
      refine ha.trans ?_
      change (∫ x in U, f (F x) * k (Q (F x)) ∂μ) =
        ∫ x, U.indicator (f ∘ F) x * k (p (q x)) ∂μ
      rw [← integral_indicator h.openSet.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx,Function.comp_apply,h.intertwines x hx]
      · simp only [indicator_of_notMem hx,zero_mul]
    have hb : (n : ℝ) * (∫ y, E y * k y ∂κ) = ∫ y, D y * k (p y) ∂ρ := by
      have hb := integral_map (μ := ρ) p.continuous.measurable.aemeasurable
        (E.continuous.mul hk).aestronglyMeasurable
      rw [h.base,integral_smul_nnreal_measure] at hb
      refine hb.trans ?_
      change (∫ y, D (p.symm (p y)) * k (p y) ∂ρ) = _
      simp only [Homeomorph.symm_apply_apply]
    have he := ha.trans ((hd.isRealTestDensity hq g _ (hk.comp p.continuous)).trans hb.symm)
    change _ = ∫ y, ((n / m : ℝ≥0) : ℝ) * E y * k y ∂κ
    simp only [mul_assoc,integral_const_mul,NNReal.coe_div]
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h.ne_zero
    rw [div_mul_eq_mul_div,eq_div_iff hm,mul_comm _ (m : ℝ)]
    exact he
  · intro y
    rw [integral_smul_nnreal_measure,integral_map (f := ⇑f) h.continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    change ((n / m : ℝ≥0) : ℝ) * D (p.symm (p y)) = _
    rw [Homeomorph.symm_apply_apply]
    change ((n / m : ℝ≥0) : ℝ) * (∫ x, U.indicator (f ∘ F) x ∂ν y) = _
    rw [integral_indicator h.openSet.measurableSet]
    rfl

variable [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsFiniteMeasureOnCompacts κ] [κ.IsOpenPosMeasure]
    {q' : X → Y} {μ' : Measure X} {ρ' : Measure Y} {U' : Set X} {F' : X → X}
    {p' : Y ≃ₜ Y} {m' n' : ℝ≥0} {ν' : Y → Measure X}

/-- Equality of transported, scaled fibers at every pair of matching levels. -/
theorem map_eq (h' : IsFiberChart q' μ' ρ' U' F' p' Q ω κ m' n')
    (hd : HasContinuousFiberDensity q μ ρ ν) (hd' : HasContinuousFiberDensity q' μ' ρ' ν')
    (hq : Continuous q) (hq' : Continuous q') (hQ : Continuous Q)
    {y y' : Y} (he : p y = p' y')
    [IsFiniteMeasureOnCompacts (ν y)] [IsFiniteMeasureOnCompacts (ν' y')] :
    (n/m) • ((ν y).restrict U).map F = (n'/m') • ((ν' y').restrict U').map F' := by
  have : IsFiniteMeasure ((ν y).restrict U) := ⟨by rw [restrict_apply_univ]; exact h.compact.measure_lt_top⟩
  have : IsFiniteMeasure ((ν' y').restrict U') := ⟨by rw [restrict_apply_univ]; exact h'.compact.measure_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨D,hD,hf⟩ := h.density hd hq hQ f
  obtain ⟨E,hE,hf'⟩ := h'.density hd' hq' hQ f
  rw [← hf y,← hf' y',he,hD.unique hE]

/-- A common measurable test set in the chart gives equal scaled masses. -/
theorem mass_eq (h' : IsFiberChart q' μ' ρ' U' F' p' Q ω κ m' n')
    (hd : HasContinuousFiberDensity q μ ρ ν) (hd' : HasContinuousFiberDensity q' μ' ρ' ν')
    (hq : Continuous q) (hq' : Continuous q') (hQ : Continuous Q)
    {y y' : Y} (he : p y = p' y')
    [IsFiniteMeasureOnCompacts (ν y)] [IsFiniteMeasureOnCompacts (ν' y')]
    {S A A' : Set X} (hs : MeasurableSet S)
    (ha : F ⁻¹' S ∩ U = A) (ha' : F' ⁻¹' S ∩ U' = A') :
    ((n/m : ℝ≥0) : ℝ) * (ν y A).toReal = ((n'/m' : ℝ≥0) : ℝ) * (ν' y' A').toReal := by
  have hm := congrArg (fun d : Measure X => d S) (h.map_eq h' hd hd' hq hq' hQ he)
  rw [Measure.smul_apply,Measure.smul_apply,map_apply h.continuous.measurable hs,
    map_apply h'.continuous.measurable hs,restrict_apply (h.continuous.measurable hs),
    restrict_apply (h'.continuous.measurable hs),ha,ha'] at hm
  simpa only [ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal] using
    congrArg ENNReal.toReal hm

end IsFiberChart
end Langlands.Global.WeilSiegel
