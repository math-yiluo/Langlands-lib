import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Group.OpenHomLeftQuotient

/-! # Cancelling the same kernel in two Weil integrals -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

variable {C G : Type*} [Group C] [Group G] [TopologicalSpace C] [TopologicalSpace G]
  [IsTopologicalGroup C] [IsTopologicalGroup G] {L : Subgroup C} {H : Subgroup G}

/-- An open homomorphism with specified inverse image of a subgroup. -/
structure OpenProjection (L : Subgroup C) (H : Subgroup G) where
  hom : C →* G
  continuous : Continuous hom
  isOpenMap : IsOpenMap hom
  comap : L = H.comap hom

namespace OpenProjection

variable (p : OpenProjection L H)

omit [IsTopologicalGroup C] [IsTopologicalGroup G] in
theorem rel (x y : C) : QuotientGroup.rightRel L x y ↔
    QuotientGroup.rightRel H (p.hom x) (p.hom y) := by
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
  conv_lhs => rw [p.comap]
  simp only [Subgroup.mem_comap, map_mul, map_inv]

/-- The open part of the target quotient parametrized by the source. -/
def chart : LeftQuotient L → LeftQuotient H :=
  Quotient.map p.hom fun x y h => (p.rel x y).mp h

omit [IsTopologicalGroup C] [IsTopologicalGroup G] in
@[simp] theorem chart_mk (x : C) : p.chart (leftQuotientMap L x) =
    leftQuotientMap H (p.hom x) := rfl

theorem isOpenEmbedding_chart : IsOpenEmbedding p.chart := by
  have hq := leftQuotient_isOpenQuotientMap L
  have hr := leftQuotient_isOpenQuotientMap H
  have he : p.chart ∘ leftQuotientMap L = leftQuotientMap H ∘ p.hom := rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hq.isQuotientMap.continuous_iff.mpr (hr.continuous.comp p.continuous)
  · intro a b
    exact Quotient.inductionOn₂ a b fun x y h =>
      Quotient.sound ((p.rel x y).mpr (Quotient.exact h))
  · intro s hs
    have ht := (hr.isOpenMap.comp p.isOpenMap) _ (hq.continuous.isOpen_preimage s hs)
    rw [← he, Set.image_comp, Set.image_preimage_eq _ hq.surjective] at ht
    exact ht

variable [MeasurableSpace C] [MeasurableSpace G] [MeasurableSpace L] [MeasurableSpace H]

/-- The ambient groups and subgroups both use the same kernel measure.
The target functions are extended by zero off the open image. -/
def SameKernel (dc : Measure C) (dl : Measure L) (dg : Measure G) (dh : Measure H) : Prop :=
  ∃ dk : Measure p.hom.ker,
    (∀ f : C → ℝ≥0∞, Measurable f → ∃ F : G → ℝ≥0∞, Measurable F ∧
      (∀ y, y ∉ Set.range p.hom → F y = 0) ∧
      (∀ c, F (p.hom c) = ∫⁻ k, f (k.val * c) ∂dk) ∧
      (∫⁻ g, F g ∂dg) = ∫⁻ c, f c ∂dc) ∧
    ∀ (f : C → ℝ≥0∞) (F : H → ℝ≥0∞), Measurable f → Measurable F →
      (∀ h : H, h.val ∉ Set.range p.hom → F h = 0) →
      (∀ (l : L) (h : H), h.val = p.hom l.val →
        F h = ∫⁻ k, f (k.val * l.val) ∂dk) →
      (∫⁻ h, F h ∂dh) = ∫⁻ l, f l.val ∂dl

variable [BorelSpace C] [BorelSpace G] [BorelSpace H]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {dc : Measure C} {dl : Measure L} {dg : Measure G} {dh : Measure H}
  [IsFiniteMeasureOnCompacts dg] [dh.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dh]
  {ν : Measure (LeftQuotient H)}

variable {p} in
/-- The mass of a set in the open chart is determined by the two source measures. -/
theorem SameKernel.measure_chart (hp : p.SameKernel dc dl dg dh) (hH : IsClosed (H : Set G))
    (hν : IsCompatible H dg dh ν) {ρ : C → ℝ≥0∞} (hρ : IsNormalizingFunction L dl ρ)
    {s : Set (LeftQuotient L)} (hs : MeasurableSet s) :
    ν (p.chart '' s) = ∫⁻ c, (leftQuotientMap L ⁻¹' s).indicator ρ c ∂dc := by
  classical
  let f := (leftQuotientMap L ⁻¹' s).indicator ρ
  have hf : Measurable f := hρ.measurable.indicator
    (hs.preimage (leftQuotient_isOpenQuotientMap L).continuous.measurable)
  obtain ⟨dk, hG, hL⟩ := hp
  obtain ⟨F, hF, hz, hker, hmass⟩ := hG f hf
  have him := p.isOpenEmbedding_chart.measurableEmbedding.measurableSet_image' hs
  suffices havg : quotientAverageENNReal H dh F = (p.chart '' s).indicator 1 by
    change ν (p.chart '' s) = ∫⁻ c, f c ∂dc
    rw [← hmass, hν.lintegral_eq_lintegral_quotientAverageENNReal hH F hF,
      havg, lintegral_indicator_one him]
  funext q
  by_cases hq : q ∈ Set.range p.chart
  · obtain ⟨a, rfl⟩ := hq
    obtain ⟨c, rfl⟩ := (leftQuotient_isOpenQuotientMap L).surjective a
    rw [chart_mk]
    change (∫⁻ h : H, F (h.val * p.hom c) ∂dh) = _
    rw [hL (fun x => f (x * c)) (fun h => F (h.val * p.hom c))
      (hf.comp (continuous_mul_const c).measurable)
      (hF.comp (continuous_subtype_val.mul_const _).measurable) _ _]
    · have he (l : L) : leftQuotientMap L (l.val * c) = leftQuotientMap L c :=
        leftQuotientMap_subgroup_mul L l c
      rw [← p.chart_mk]
      by_cases hc : leftQuotientMap L c ∈ s
      · rw [indicator_of_mem (mem_image_of_mem p.chart hc)]
        simpa only [f, indicator, mem_preimage, he, hc, ite_true, Pi.one_apply] using
          hρ.lintegral_eq_one c
      · rw [indicator_of_notMem (fun h => hc (p.isOpenEmbedding_chart.injective.mem_set_image.mp h))]
        simp only [f, indicator, mem_preimage, he, hc, ↓reduceIte, lintegral_zero]
    · intro h hh
      apply hz
      rintro ⟨b, hb⟩
      exact hh ⟨b * c⁻¹, by rw [map_mul, map_inv, hb, mul_inv_cancel_right]⟩
    · intro l h he
      rw [he, ← map_mul, hker]
      simp only [mul_assoc]
  · rw [indicator_of_notMem (fun h => hq (image_subset_range _ _ h))]
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverageENNReal_mk, ← lintegral_zero (μ := dh)]
      refine lintegral_congr fun h => hz _ ?_
      rintro ⟨b, hb⟩
      exact hq ⟨leftQuotientMap L b, by rw [chart_mk, hb, leftQuotientMap_subgroup_mul]; rfl⟩

end OpenProjection

section Full

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {dg : Measure G} {dh : Measure H} [IsFiniteMeasureOnCompacts dg]
  [dh.IsMulRightInvariant] [IsFiniteMeasureOnCompacts dh] {ν : Measure (LeftQuotient H)}

/-- On the point quotient, the Weil formula recovers the relative Haar scale. -/
theorem IsCompatible.full_mass (hν : IsCompatible H dg dh ν) (ht : H = ⊤)
    {s : Set G} (hs : MeasurableSet s) :
    dg s = dh.map Subtype.val s * ν univ := by
  have hc : IsClosed (H : Set G) := by rw [ht]; exact isClosed_univ
  have he : quotientAverageENNReal H dh (s.indicator 1) = fun _ => dh.map Subtype.val s := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      let b : H := ⟨g, by rw [ht]; trivial⟩
      have hv : Measurable (Subtype.val : H → G) := continuous_subtype_val.measurable
      rw [quotientAverageENNReal_mk, Measure.map_apply hv hs]
      have hm := hs.preimage hv
      have hfun : (fun h : H => s.indicator (1 : G → ℝ≥0∞) (h.val * g)) =
          fun h : H => ((Subtype.val : H → G) ⁻¹' s).indicator 1 (h * b) := by
        funext h
        by_cases hh : h.val * g ∈ s
        · rw [indicator_of_mem hh, indicator_of_mem (show h * b ∈ (Subtype.val : H → G) ⁻¹' s from hh)]
          rfl
        · rw [indicator_of_notMem hh, indicator_of_notMem
            (show h * b ∉ (Subtype.val : H → G) ⁻¹' s from hh)]
      rw [hfun]
      rw [(measurePreserving_mul_right dh b).lintegral_comp (measurable_one.indicator hm),
        lintegral_indicator_one hm]
  rw [← lintegral_indicator_one hs, hν.lintegral_eq_lintegral_quotientAverageENNReal hc _
    (measurable_one.indicator hs), he, lintegral_const]

/-- The full-subgroup test for a unit quotient mass. -/
theorem IsCompatible.full_mass_one_iff [dg.IsOpenPosMeasure]
    (hν : IsCompatible H dg dh ν) (ht : H = ⊤) : ν univ = 1 ↔ dh.map Subtype.val = dg := by
  constructor
  · intro hm
    ext s hs
    rw [hν.full_mass ht hs, hm, mul_one]
  · intro he
    obtain ⟨s, hs, hk⟩ := exists_compact_mem_nhds (1 : G)
    have hp := measure_pos_of_mem_nhds (μ := dg) hk
    have hm := hν.full_mass ht hs.measurableSet
    rw [he] at hm
    exact (ENNReal.mul_right_inj hp.ne' hs.measure_lt_top.ne).mp (hm.symm.trans (mul_one _).symm)

end Full
end Langlands.QuotientIntegration
