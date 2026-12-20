import Langlands.Endoscopy.Generic.SliceDifferential

/-! # Product Haar density for charts tangent to addition -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
universe g h

/-- Given local multiplication laws strictly tangent to addition, normalize
an additive Haar measure to match a prescribed Haar measure on the product. -/
def ProductDensityStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F]
    {S T : Type} [NormedAddCommGroup S] [NormedSpace F S] [IsUltrametricDist S] [ProperSpace S]
    [NormedAddCommGroup T] [NormedSpace F T] [IsUltrametricDist T] [ProperSpace T]
    [MeasurableSpace (S × T)] [BorelSpace (S × T)]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace (G × H)] [BorelSpace (G × H)]
    (e : OpenPartialHomeomorph S G) (b : OpenPartialHomeomorph T H)
    (α : Measure (G × H)) [α.IsHaarMeasure],
    ChartAddition F e → ChartAddition F b →
    ∃ ω : Measure (S × T), ω.IsAddHaarMeasure ∧ ChartDensity ω α (e.prod b)

end Langlands.Endoscopy.Generic
