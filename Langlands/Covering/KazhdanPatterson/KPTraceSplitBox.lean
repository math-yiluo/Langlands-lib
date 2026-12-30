import Langlands.Covering.KazhdanPatterson.KPFixedCentreSplitAction

/-! # Comparing the split action scalars on a common measurable set -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open MeasureTheory MeasureTheory.Measure

private theorem split_mass {G P H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] [LocallyCompactSpace P]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [LocallyCompactSpace H]
    (e : G ≃ₜ* P × H) (α : Measure P) [α.IsHaarMeasure] (μ : Measure H) [μ.IsHaarMeasure]
    {Γ : Subgroup H} (t : KPTraceCentralTest Γ) (η : Measure G) [η.IsHaarMeasure]
    (c : ℂ) (W : Set G) :
    kpSplitActionScale e α μ t η c * η.real W =
      (∫ z, t.w z ∂t.μ) * (((α.prod μ).map e.symm).real W : ℂ) * c⁻¹ := by
  let β := (α.prod μ).map e.symm
  have : β.IsHaarMeasure := e.symm.isHaarMeasure_map _
  have h : β.real W = (haarScalarFactor β η : ℝ) * η.real W := by
    conv_lhs => rw [measureReal_def,isMulLeftInvariant_eq_smul β η,Measure.smul_apply,
      ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
    rfl
  rw [kpSplitActionScale,t.cutScalar_self,h,Complex.ofReal_mul]
  ring

/-- The split action factors agree after multiplying by the respective
volumes of corresponding measurable sets. -/
def KPTraceSplitBoxStatement : Prop :=
  ∀ {G B P H M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [LocallyCompactSpace G]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] [LocallyCompactSpace B]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] [LocallyCompactSpace P]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [LocallyCompactSpace H]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [LocallyCompactSpace M]
    (e : G ≃ₜ* P × H) (d : B ≃ₜ* P × M) (f : B → G) (p : M → H),
    (∀ y, e (f y) = ((d y).1, p (d y).2)) → Continuous p →
    ∀ (α : Measure P) [α.IsHaarMeasure] (μ : Measure H) [μ.IsHaarMeasure]
      (ν : Measure M) [ν.IsHaarMeasure], ν.map p = μ →
    ∀ {Γ : Subgroup H} {Δ : Subgroup M} (t : KPTraceCentralTest Γ) (s : KPTraceCentralTest Δ),
    (∫ z, t.w z ∂t.μ) = (∫ z, s.w z ∂s.μ) →
    ∀ (ξ : Measure G) [ξ.IsHaarMeasure] (η : Measure B) [η.IsHaarMeasure]
      (c : ℂ) (W : Set G), MeasurableSet W → MeasurableSet (f ⁻¹' W) ∧
    kpSplitActionScale d α ν s η c * η.real (f ⁻¹' W) = kpSplitActionScale e α μ t ξ c * ξ.real W

theorem kpTraceSplitBox : KPTraceSplitBoxStatement := by
  intro G B P H M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    e d f p h hp α _ μ _ ν _ hν Γ Δ t s hts ξ _ η _ c W hw
  have hc : Continuous f := by
    have h' : f = e.symm ∘ Prod.map id p ∘ d := by
      funext y
      exact (e.symm_apply_eq.mpr (h y).symm).symm
    rw [h']
    exact e.symm.continuous.comp ((continuous_id.prodMap hp).comp d.continuous)
  have he : f ∘ d.symm = e.symm ∘ Prod.map id p := by
    funext x
    apply e.injective
    simp only [Function.comp_apply,h,ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hmap : ((α.prod ν).map d.symm).map f = (α.prod μ).map e.symm := by
    rw [Measure.map_map hc.measurable (show Measurable d.symm from d.symm.continuous.measurable),he,
      ← Measure.map_map (show Measurable e.symm from e.symm.continuous.measurable)
        (measurable_id.prodMap hp.measurable), ← Measure.map_prod_map _ _ measurable_id hp.measurable,
      Measure.map_id,hν]
  refine ⟨hc.measurable hw,?_⟩
  rw [split_mass,split_mass,hts,measureReal_def,← Measure.map_apply hc.measurable hw,hmap]
  rfl

end Langlands.KazhdanPatterson
