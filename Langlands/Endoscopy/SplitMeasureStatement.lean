import Langlands.Endoscopy.SplitOrbital

/-! # Haar normalization of the split quotient chart -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.splitTwist
open TraceFormula QuotientIntegration

universe u v

/-- The second conjugator is changed by the given isomorphism followed by left
translation, with translating element depending on the first conjugator. -/
theorem measurePreserving_ambientChart
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type v} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (τ : H ≃ₜ* G) (δ : G × H)
    {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
    {η : Measure H} [SFinite η] (hτ : MeasurePreserving τ η μ) :
    MeasurePreserving (ambientChart τ δ) (μ.prod η) (μ.prod μ) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun x y => x⁻¹ * δ.1 * τ y) ?_ ?_
  · exact (ambientChart τ δ).continuous.snd.measurable
  · exact Filter.Eventually.of_forall fun x =>
      ((measurePreserving_mul_left μ (x⁻¹ * δ.1)).comp hτ).map_eq

/-- With matched ambient and centralizer Haar measures the inverse chart carries
ordinary quotient measure times Haar measure to twisted quotient measure. -/
def SplitMeasureStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (τ : H ≃ₜ* G) (δ : G × H),
    let C := twistedCentralizer (splitTwist τ.toMulEquiv) δ
    let Z := twistedCentralizer (MonoidHom.id G) (norm τ.toMulEquiv δ)
    ∀ [MeasurableSpace C] [BorelSpace C] [MeasurableSpace Z] [BorelSpace Z]
      [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
      [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
      (μ : Measure G) [μ.IsHaarMeasure] (η : Measure H) [η.IsHaarMeasure]
      (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
      (μZ : Measure Z) [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
      (νC : Measure (LeftQuotient C)) (νZ : Measure (LeftQuotient Z)),
      MeasurePreserving τ η μ →
      MeasurePreserving (centralizerEquiv τ.toMulEquiv δ) μC μZ →
      IsCompatible C (μ.prod η) μC νC → IsCompatible Z μ μZ νZ →
      MeasurePreserving (quotientChart τ δ).symm (νZ.prod μ) νC

end Langlands.Endoscopy.splitTwist
