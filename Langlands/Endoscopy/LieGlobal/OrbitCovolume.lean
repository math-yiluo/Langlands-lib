import Langlands.Analysis.Local.QuotientMeasure

/-! # Covolume and descent on a contributing orbit -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.LieGlobal

open QuotientIntegration

universe u

/-- Descend an absolutely integrable continuous orbital summand from the
discrete quotient. A nonzero value forces the intermediate volume to be finite. -/
def OrbitCovolumeStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L C : Subgroup G}, IsDiscrete (L : Set G) → IsClosed (C : Set G) → L ≤ C →
    ∀ [MeasurableSpace (LeftQuotient L)] [BorelSpace (LeftQuotient L)]
      [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
      [MeasurableSpace (LeftQuotient (L.subgroupOf C))]
      [BorelSpace (LeftQuotient (L.subgroupOf C))]
      {mG : Measure G} [IsFiniteMeasureOnCompacts mG]
      {mC : Measure C} [mC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts mC]
      {νL : Measure (LeftQuotient L)} {νC : Measure (LeftQuotient C)}
      {νD : Measure (LeftQuotient (L.subgroupOf C))},
      IsCompatible L mG Measure.count νL → IsCompatible C mG mC νC →
      IsCompatible (L.subgroupOf C) mC Measure.count νD →
      ∀ (F : G → ℂ), Continuous F → (∀ c : C, ∀ g, F (c.val * g) = F g) →
      Integrable (fun p => F p.out) νL →
      ((∃ g, F g ≠ 0) → νD Set.univ ≠ ⊤) ∧
      Integrable (fun q => F q.out) νC ∧
      (∫ p, F p.out ∂νL) = ((νD Set.univ).toReal : ℂ) * ∫ q, F q.out ∂νC

end Langlands.Endoscopy.LieGlobal
