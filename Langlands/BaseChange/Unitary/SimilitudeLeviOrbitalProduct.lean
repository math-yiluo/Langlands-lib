import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalPi
import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalSlice
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Product orbital integration with prescribed centralizer normalization -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.Unitary.OrbitalMeasuresAt

open MeasureTheory _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {H J G : Type*} [Group H] [Group J] [Group G]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup J] [IsTopologicalGroup G]
  [LocallyCompactSpace H] [LocallyCompactSpace J] [LocallyCompactSpace G]
  [SecondCountableTopology H] [SecondCountableTopology J]
  [T2Space H] [T2Space J] [T2Space G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace J] [BorelSpace J]
  [MeasurableSpace G] [BorelSpace G]
  (D : H × J ≃ₜ* G) (σ : H →* H) (τ : J →* J) (θ : G →* G)
  (hθ : ∀ p, θ (D p) = D (σ p.1, τ p.2)) (δ : G)
  {μH : Measure H} {μJ : Measure J} {μ : Measure G}
  [μH.IsHaarMeasure] [μJ.IsHaarMeasure]
  (m : OrbitalMeasuresAt σ μH (D.symm δ).1) (n : OrbitalMeasuresAt τ μJ (D.symm δ).2)
  (o : OrbitalMeasuresAt θ μ δ)

local notation "A" => twistedCentralizer σ (Prod.fst (D.symm δ))
local notation "B" => twistedCentralizer τ (Prod.snd (D.symm δ))
local notation "C" => twistedCentralizer θ δ

set_option maxHeartbeats 1200000 in
/-- The factor centralizer measures can be compared after embedding in the
ambient group. A scalar on the centralizer is cancelled on the quotient. -/
theorem smul_quotient_eq_product (hσ : Continuous σ) (hτ : Continuous τ)
    (hc : Continuous θ) (hμ : μ = (μH.prod μJ).map D) (q : ℝ≥0)
    (ho : o.centralizer.map Subtype.val = q •
      ((m.centralizer.map Subtype.val).prod (n.centralizer.map Subtype.val)).map D) :
    q • o.quotient = twistedOrbitProductMeasure D σ τ θ hθ δ m.quotient n.quotient := by
  have hA := isClosed_twistedCentralizer σ hσ (D.symm δ).1
  have hB := isClosed_twistedCentralizer τ hτ (D.symm δ).2
  have hC := isClosed_twistedCentralizer θ hc δ
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology A := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  have := m.haar
  have := n.haar
  have := m.rightInvariant
  have := n.rightInvariant
  have := o.rightInvariant
  let κ := twistedCentralizerProductMeasure D σ τ θ hθ δ m.centralizer n.centralizer
  have hmap : κ.map (Subtype.val : C → G) =
      ((m.centralizer.map Subtype.val).prod (n.centralizer.map Subtype.val)).map D := by
    let e := twistedCentralizerProductEquiv D σ τ θ hθ δ
    let p := (prodSubgroupHomeomorph A B).symm
    have he : Measurable (e : (Subgroup.prod A B) → C) := e.continuous.measurable
    have hp : Measurable (p : A × B → (Subgroup.prod A B)) := p.continuous.measurable
    change (Measure.map (e : (Subgroup.prod A B) → C) (Measure.map p
      (m.centralizer.prod n.centralizer))).map Subtype.val = _
    rw [Measure.map_map measurable_subtype_coe he,
      Measure.map_map (measurable_subtype_coe.comp he) hp,
      Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      Measure.map_map (show Measurable (⇑D) from D.continuous.measurable) (measurable_subtype_coe.prodMap measurable_subtype_coe)]
    rfl
  have hκ : o.centralizer = q • κ := by
    apply hC.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    rw [Measure.map_smul q measurable_subtype_coe.aemeasurable]
    exact ho.trans (congrArg (q • ·) hmap.symm)
  have hprod := twistedOrbitProductMeasure_isCompatible D σ τ θ hθ δ μH μJ
    m.centralizer n.centralizer m.quotient n.quotient hA hB m.compatible n.compatible
  exact (hprod.smul_eq_smul hC o.compatible (a := 1) (by rwa [one_smul]) hκ).trans (one_smul _ _)

include hθ in
set_option maxHeartbeats 1000000 in
/-- The scaled full orbital integral is the last orbital integral of the slice
whenever the full orbit is integrable. -/
theorem smul_integral_eq_slice (hσ : Continuous σ) (hτ : Continuous τ)
    (hc : Continuous θ) (hμ : μ = (μH.prod μJ).map D) (q : ℝ≥0)
    (ho : o.centralizer.map Subtype.val = q •
      ((m.centralizer.map Subtype.val).prod (n.centralizer.map Subtype.val)).map D)
    (f : G → ℂ) (hf : Integrable (twistedOrbitFunction θ δ f) o.quotient) :
    (q : ℝ) • twistedOrbitalIntegral θ δ o.quotient f =
      twistedOrbitalIntegral τ (D.symm δ).2 n.quotient (orbitalSlice D σ δ m.quotient f) := by
  have := m.rightInvariant
  have := n.rightInvariant
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : LocallyCompactSpace (LeftQuotient B) := leftQuotient_locallyCompactSpace B
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : SecondCountableTopology (LeftQuotient B) :=
    (leftQuotient_isOpenQuotientMap B).secondCountableTopology
  have : m.quotient.Regular := m.compatible.regular
  have : n.quotient.Regular := n.compatible.regular
  have h := smul_quotient_eq_product D σ τ θ hθ δ m n o hσ hτ hc hμ q ho
  rw [← twistedOrbitalIntegral_smul_measure, h]
  apply twistedOrbitalIntegral_eq_slice
  rw [← h]
  exact hf.smul_measure ENNReal.coe_ne_top

end Langlands.BaseChange.Unitary.OrbitalMeasuresAt
