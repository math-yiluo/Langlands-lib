import Langlands.Analysis.Local.HaarProductFactors

/-! # Right invariance of the Haar factors of a product -/

open MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.QuotientIntegration

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [MeasurableSpace G] [MeasurableSpace H]

/-- Right invariance of a Haar product passes to the two s-finite factors. -/
abbrev ProductRightInvariantFactorsStatement
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [SecondCountableTopology H]
    [BorelSpace G] [BorelSpace H] (μ : Measure G) (ν : Measure H)
    [SFinite μ] [SFinite ν] : Prop :=
  (μ.prod ν).IsHaarMeasure → (μ.prod ν).IsMulRightInvariant →
    μ.IsMulRightInvariant ∧ ν.IsMulRightInvariant

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  [LocallyCompactSpace G] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace G] [BorelSpace H]

theorem productRightInvariantFactors (μ : Measure G) (ν : Measure H)
    [SFinite μ] [SFinite ν] : ProductRightInvariantFactorsStatement μ ν := by
  intro hprod hright
  let := hprod
  let := hright
  have hinv : (μ.prod ν).inv = μ.inv.prod ν.inv := by
    change (μ.prod ν).map (fun x : G × H => x⁻¹) = _
    exact (Measure.map_prod_map μ ν measurable_inv measurable_inv).symm
  have hhaar : (μ.prod ν).inv.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := inferInstance }
  obtain ⟨hμ, hν⟩ := haarProductFactors μ.inv ν.inv (hinv ▸ hhaar)
  let := hμ
  let := hν
  exact ⟨μ.inv_inv ▸ inferInstanceAs μ.inv.inv.IsMulRightInvariant,
    ν.inv_inv ▸ inferInstanceAs ν.inv.inv.IsMulRightInvariant⟩

end Langlands.QuotientIntegration
