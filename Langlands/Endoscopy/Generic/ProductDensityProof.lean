import Langlands.Endoscopy.Generic.ProductDensity
import Langlands.Endoscopy.Generic.ChartVolumeProof
import Langlands.Analysis.Local.WeylChartCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Matching the normalization of the product chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure
universe g h

private theorem normalizeChart {V : Type} [NormedAddCommGroup V] [mV : MeasurableSpace V]
    [BorelSpace V] {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [LocallyCompactSpace L] [SecondCountableTopology L] [mL : MeasurableSpace L] [BorelSpace L]
    (e : OpenPartialHomeomorph V L) (α : Measure L) [α.IsHaarMeasure]
    (h0 : 0 ∈ e.source) (he : LocalHaarChart e) :
    ∃ ω : Measure V, ω.IsAddHaarMeasure ∧ ChartDensity ω α e := by
  have hv : mV = borel V := BorelSpace.measurable_eq
  have hl : mL = borel L := BorelSpace.measurable_eq
  subst mV mL
  let := borel V
  let := borel L
  obtain ⟨μ, hμ, ν, hν, U, hU, h⟩ := he
  refine ⟨haarScalarFactor α ν • μ,
    IsAddHaarMeasure.nnreal_smul _ (haarScalarFactor_pos_of_isHaarMeasure α ν).ne',
    h0, U, hU, ?_⟩
  intro K hK hk
  have ha := congrArg (fun β : Measure L => β (e '' K)) (isMulLeftInvariant_eq_smul α ν)
  exact ha.trans (by rw [Measure.smul_apply, Measure.smul_apply, (h K hK hk).2])

private theorem prodAddition {F : Type} [NontriviallyNormedField F]
    {S T : Type} [NormedAddCommGroup S] [NormedSpace F S]
    [NormedAddCommGroup T] [NormedSpace F T]
    {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    {e : OpenPartialHomeomorph S G} {b : OpenPartialHomeomorph T H}
    (he : ChartAddition F e) (hb : ChartAddition F b) : ChartAddition F (e.prod b) := by
  refine ⟨⟨he.1, hb.1⟩, Prod.ext he.2.1 hb.2.1, ?_⟩
  let x := ContinuousLinearMap.fst F (S × T) (S × T)
  let y := ContinuousLinearMap.snd F (S × T) (S × T)
  let i := ContinuousLinearMap.fst F S T
  let j := ContinuousLinearMap.snd F S T
  let p := (i.comp x).prod (i.comp y)
  let q := (j.comp x).prod (j.comp y)
  have hp := he.2.2.comp (0 : (S × T) × (S × T)) p.hasStrictFDerivAt
  have hq := hb.2.2.comp (0 : (S × T) × (S × T)) q.hasStrictFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hp hq
  exact hp.prodMk hq

theorem productDensity : ProductDensityStatement.{g,h} := by
  intro F _ S T _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ H _ _ _ _ _ _ _ _ e b α _ he hb
  have h := prodAddition he hb
  exact normalizeChart (e.prod b) α h.1 (chartVolume (e.prod b) h.1 h.2.1 h.2.2)

end Langlands.Endoscopy.Generic
