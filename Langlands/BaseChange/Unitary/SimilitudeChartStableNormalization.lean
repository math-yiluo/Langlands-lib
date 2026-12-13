import Langlands.BaseChange.Unitary.SimilitudeChartStableSum

/-! # Common centralizer normalization for stable chart sums -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory MeasureTheory.Measure Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.Shimura.KottwitzLocal
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A] [TopologicalSpace P] [IsTopologicalGroup P]
  [MeasurableSpace P] [BorelSpace P] [T2Space P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [TopologicalSpace A] [IsTopologicalGroup A]
  {ν : P →* A} {C : Subgroup A} {K : Subgroup P} {τ : P →* P}

namespace ChartOrbitalDisintegration

variable {B Q : Type*} [Group Q] [CommGroup B] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [MeasurableSpace Q] [BorelSpace Q] [T2Space Q] [LocallyCompactSpace Q]
  [SecondCountableTopology Q] [TopologicalSpace B] [IsTopologicalGroup B]
  {ξ : Q →* B} {U : Subgroup B} {L : Subgroup Q} {ρ : Q →* Q}
  {x : P} {y : Q} {μ : Measure P} {m : Measure Q}
  {η : Measure (twistedCentralizer τ x)} {b : Measure (twistedCentralizer ρ y)}
  (M : ChartOrbitalDisintegration ν C K τ x μ η)
  (N : ChartOrbitalDisintegration ξ U L ρ y m b)

/-- The measure on the intersection with the chart, in centralizer coordinates. -/
def intersectionMeasure : Measure (twistedCentralizer τ x) := M.intersectionHaar.map Subtype.val

omit [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] in
/-- Transport the intersection measure along an ambient centralizer isomorphism
which identifies the chart condition and the multiplier unit sets. -/
theorem map_intersectionMeasure (e : twistedCentralizer τ x ≃ₜ* twistedCentralizer ρ y)
    (he : MeasurePreserving e η b) (hρ : Continuous ρ) (hU : IsClosed (U.comap ξ : Set Q))
    (hK : IsOpen (K.map ν : Set A)) (hL : IsOpen (L.map ξ : Set B))
    (hmem : ∀ t, ξ (e t).val ∈ U ↔ ν t.val ∈ C)
    (hunit : ∀ t, chartMultiplierProjection ξ U (e t).val ∈ L.map (chartMultiplierProjection ξ U) ↔
      chartMultiplierProjection ν C t.val ∈ K.map (chartMultiplierProjection ν C)) :
    M.intersectionMeasure.map e = N.intersectionMeasure := by
  have : LocallyCompactSpace (twistedCentralizer ρ y) :=
    (isClosed_twistedCentralizer _ hρ y).locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer ρ y) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hH : IsClosed ((U.comap ξ).subgroupOf (twistedCentralizer ρ y) :
      Set (twistedCentralizer ρ y)) := hU.preimage continuous_subtype_val
  have heH (t : twistedCentralizer τ x) :
      e t ∈ (U.comap ξ).subgroupOf (twistedCentralizer ρ y) ↔
        t ∈ (C.comap ν).subgroupOf (twistedCentralizer τ x) := hmem t
  have := M.intersectionHaar_isHaar
  have := M.intersectionHaar_right
  have := N.intersectionHaar_isHaar
  have := N.intersectionHaar_right
  obtain ⟨-,hw⟩ := M.chartUnitSet_spec hK
  obtain ⟨hm,hw'⟩ := N.chartUnitSet_spec hL
  have ht := measurePreserving_subgroupContinuousMulEquiv_of_isCompatible e he hH heH
    M.intersection_compatible N.intersection_compatible hm (by
      ext q
      induction q using Quotient.inductionOn with
      | h t =>
        change leftQuotientMap _ (e t) ∈ chartUnitSet _ _ _ _ ↔
          leftQuotientMap _ t ∈ chartUnitSet _ _ _ _
        rw [leftQuotientMap_mem_chartUnitSet_iff, leftQuotientMap_mem_chartUnitSet_iff]
        exact hunit t) hw hw'
  rw [intersectionMeasure, intersectionMeasure, ← ht.map_eq,
    Measure.map_map he.measurable measurable_subtype_coe,
    Measure.map_map measurable_subtype_coe ht.measurable]
  rfl

omit [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] in
theorem intersectionConjugate_eq (g : P) :
    M.intersectionConjugate g = M.intersectionMeasure.map (fun t => g⁻¹ * t.val * g) := by
  have h : Measurable (fun t : twistedCentralizer τ x => g⁻¹ * t.val * g) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
  rw [intersectionMeasure, Measure.map_map h measurable_subtype_coe]
  rfl

end ChartOrbitalDisintegration

local notation "J" => Subgroup.comap ν C

/-- If all centralizer measures differ from the intersection measures by the
same scale, the same factor relates the chart sum to the ambient sum. -/
theorem ChartOrbitalFamily.stableLinear_eq_chart_smul
    {μ : Measure P} [μ.IsHaarMeasure] {X : Set P} (r : ChartOrbitalFamily τ μ X)
    {σ : J →* J} {Y : Set J} (s : ConjugacyRepresentatives σ Y)
    {m : Measure J} [m.IsHaarMeasure] [m.IsMulRightInvariant] (o : RegularOrbitalMeasures σ m Y)
    (hJ : IsClosed (J : Set P)) (hσ : ∀ j : J, (σ j).val = τ j.val)
    (hc : Continuous σ) (ht : Continuous τ) (hm : m (K.subgroupOf J).carrier = 1)
    (hμ : μ K.carrier = 1) (hY : ∀ y : J, y ∈ Y ↔ y.val ∈ X)
    (hX : ∀ x ∈ X, ∀ g : P, twistedConj τ g x ∈ X)
    (hr : ∀ i, (r.reps.rep i).val ∈ J)
    (hd : ∀ x : J, x.val ∈ X → HasChartOrbitalDisintegration ν C K τ x)
    {d : ℝ≥0} (hd0 : d ≠ 0)
    (hn : ∀ i (M : ChartOrbitalDisintegration ν C K τ (r.reps.rep i).val μ
        (r.measures.centralizer (r.reps.rep i))) g j,
      twistedConj τ g (r.reps.rep i).val = (s.rep j).val.val →
        d • (o.centralizer (s.rep j)).map (fun t => t.val.val) = M.intersectionConjugate g)
    {f : SchwartzBruhat J} {F : SchwartzBruhat P} (hf : IsChartSphericalExtension J K f F) :
    (∀ j, Integrable (twistedOrbitFunction σ (s.rep j).val (f : J → ℂ)) (o.quotient (s.rep j))) ∧
      s.signedOrbitalIntegral o (fun _ => 1) f = d • r.stableLinear F := by
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨p,hp⟩ := exists_regularOrbitalMeasures_of_centralizer σ m
    (fun y : Y => d • o.centralizer y) (fun y => isClosed_twistedCentralizer _ hc _)
    (fun y => by
      have := o.haar y
      exact Measure.IsHaarMeasure.smul (o.centralizer y)
        (ENNReal.coe_ne_zero.mpr hd0) ENNReal.coe_ne_top)
    (fun y => by have := o.rightInvariant y; infer_instance)
  obtain ⟨hi,he⟩ := r.stableLinear_eq_chart s p hJ hσ hc ht hm hμ hY hX hr hd
    (fun i M g j hj => by
      rw [hp,Measure.map_smul]
      · exact hn i M g j hj
      · exact (measurable_subtype_coe.comp measurable_subtype_coe).aemeasurable) hf
  have hq (y : Y) : o.quotient y = d • p.quotient y := by
    have := o.haar y
    have := o.rightInvariant y
    have := p.rightInvariant y
    have hs := (o.compatible y).smul_eq_smul (isClosed_twistedCentralizer _ hc _)
      (p.compatible y) (a := 1) (b := d) (one_smul _ _).symm (by rw [hp])
    rwa [one_smul,eq_comm] at hs
  refine ⟨fun j => ?_, ?_⟩
  · rw [hq]
    exact (hi j).smul_measure_nnreal
  · rw [he]
    simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hq, twistedOrbitalIntegral, integral_smul_nnreal_measure]
      rfl

end Langlands.BaseChange.Unitary
