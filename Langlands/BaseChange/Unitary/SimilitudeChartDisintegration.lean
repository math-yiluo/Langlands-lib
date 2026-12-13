import Langlands.BaseChange.Unitary.SimilitudeChartClassSum

/-! # Reduction of chart disintegration to one ambient normalization -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A] [TopologicalSpace P] [IsTopologicalGroup P]
  {ν : P →* A} {C B' : Subgroup A} {K : Subgroup P} {τ : P →* P} {x : C.comap ν}

section Ambient

variable [MeasurableSpace P] [BorelSpace P]

/-- One pair of two-sided Haar measures with integrability on its orbital quotient. -/
def HasIntegrableOrbitalMeasure (τ : P →* P) (y : P) : Prop :=
  let T := twistedCentralizer τ y
  ∃ (μ : Measure P) (η : Measure T) (_ : μ.IsHaarMeasure) (_ : μ.IsMulRightInvariant)
    (_ : η.IsHaarMeasure) (_ : η.IsMulRightInvariant) (a : Measure (LeftQuotient T)),
    IsCompatible T μ η a ∧ ∀ F : SchwartzBruhat P,
      Integrable (twistedOrbitFunction τ y (F : P → ℂ)) a

variable [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]

/-- A single normalization suffices for arbitrary Haar measures on the two groups. -/
theorem HasIntegrableOrbitalMeasure.forall_haar {y : P} (h : HasIntegrableOrbitalMeasure τ y)
    (hτ : Continuous τ) (μP : Measure P) (μT : Measure (twistedCentralizer τ y))
    [μP.IsHaarMeasure] [μT.IsHaarMeasure] :
    μP.IsMulRightInvariant ∧ ∃ _ : μT.IsMulRightInvariant,
      ∀ a : Measure (LeftQuotient (twistedCentralizer τ y)),
        IsCompatible (twistedCentralizer τ y) μP μT a → ∀ F : SchwartzBruhat P,
          Integrable (twistedOrbitFunction τ y (F : P → ℂ)) a := by
  obtain ⟨μ, η, hi, hr, hi', hr', a, ha, hf⟩ := h
  have hT := isClosed_twistedCentralizer τ hτ y
  have : LocallyCompactSpace (twistedCentralizer τ y) := hT.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer τ y) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hμ := isMulLeftInvariant_eq_smul μP μ
  have hη := isMulLeftInvariant_eq_smul μT η
  have hR : μT.IsMulRightInvariant := by rw [hη]; infer_instance
  refine ⟨by rw [hμ]; infer_instance, hR, fun b hb F => ?_⟩
  have he := ha.smul_eq_smul hT hb hμ hη
  have hi : Integrable (twistedOrbitFunction τ y (F : P → ℂ)) (haarScalarFactor μT η • b) :=
    he.symm ▸ (hf F).smul_measure_nnreal (c := haarScalarFactor μP μ)
  exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr
    (haarScalarFactor_pos_of_isHaarMeasure μT η).ne') ENNReal.coe_ne_top).mp hi

end Ambient

variable [TopologicalSpace A] [IsTopologicalGroup A]

/-- At the level, the centralizer image is exactly the image of the conjugators
whose twisted conjugates lie in the chart. -/
theorem isClosed_chartCentralizerImage [T2Space (ChartMultiplierQuotient ν C)]
    (hc : ChartClassIndexing ν C B' τ x) (hν : Continuous ν) (hτ : Continuous τ)
    (hJ : IsClosed (C.comap ν : Set P)) (hk : IsCompact (K : Set P))
    (hL : IsOpen (K.map (chartMultiplierProjection ν C) : Set (ChartMultiplierQuotient ν C)))
    (hsep : B' ⊓ K.map ν ≤ (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C)) :
    IsClosed ((twistedCentralizer τ x.val).map (chartMultiplierProjection ν C) :
      Set (ChartMultiplierQuotient ν C)) := by
  let q := chartMultiplierProjection ν C
  let T := twistedCentralizer τ x.val
  let u := fun g => twistedConj τ g x.val
  have hu : Continuous u := (continuous_id.inv.mul continuous_const).mul hτ
  apply isClosed_of_isClosed_inf_of_isOpen hL
  have he : ((T.map q ⊓ K.map q : Subgroup _) : Set (ChartMultiplierQuotient ν C)) =
      q '' ((K : Set P) ∩ u ⁻¹' (C.comap ν : Set P)) := by
    ext d
    constructor
    · rintro ⟨ht, k, hk', rfl⟩
      obtain ⟨t, ht', htk⟩ := (chartMultiplierProjection_mem_map_iff ν C T k).mp ht
      refine ⟨k, ⟨hk', (hc.2.2.2.1 k).mpr (hc.2.1 ?_)⟩, rfl⟩
      exact Subgroup.mem_sup.mpr ⟨ν t, ⟨t, ht', rfl⟩, (ν t)⁻¹ * ν k,
        ⟨ν.range.mul_mem (ν.range.inv_mem ⟨t, rfl⟩) ⟨k, rfl⟩, htk⟩, mul_inv_cancel_left _ _⟩
    · rintro ⟨k, ⟨hk', hu'⟩, rfl⟩
      refine ⟨(chartMultiplierProjection_mem_map_iff ν C T k).mpr ?_, k, hk', rfl⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, b, ⟨-, hb⟩, he⟩ :=
        Subgroup.mem_sup.mp (hsep ⟨(hc.2.2.2.1 _).mp hu', k, hk', rfl⟩)
      exact ⟨t, ht, by rw [← he, inv_mul_cancel_left]; exact hb⟩
  rw [he]
  exact ((hk.inter_right (hJ.preimage hu)).image (continuous_chartMultiplierProjection hν C)).isClosed

variable [MeasurableSpace P] [BorelSpace P] [T2Space P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [T2Space A]

/-- The compact level and its multiplier image provide the quotient topology
hypotheses needed for both Weil projections. -/
theorem hasChartOrbitalDisintegration_of_integrable
    (hc : ChartClassIndexing ν C B' τ x) (hν : Continuous ν) (hτ : Continuous τ)
    (hJ : IsClosed (C.comap ν : Set P)) (hτK : ∀ k ∈ K, τ k ∈ K)
    (ho : IsOpen (K : Set P)) (hk : IsCompact (K : Set P)) (hU : IsOpen (K.map ν : Set A))
    (hsep : B' ⊓ K.map ν ≤ (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C))
    (hs : ∀ f F, IsChartSphericalExtension (C.comap ν) K f F →
      ∀ g, F (twistedConj τ g x.val) ≠ 0 → ν g ∈ B' ⊔ K.map ν)
    (hi : HasIntegrableOrbitalMeasure τ x.val) : HasChartOrbitalDisintegration ν C K τ x := by
  have hr : Continuous ν.rangeRestrict := hν.subtype_mk _
  have he : (K.map ν.rangeRestrict : Set ν.range) = Subtype.val ⁻¹' (K.map ν : Set A) := by
    ext b
    constructor
    · rintro ⟨k, hk', rfl⟩
      exact ⟨k, hk', rfl⟩
    · rintro ⟨k, hk', he⟩
      exact ⟨k, hk', Subtype.ext he⟩
  have hup : IsOpen (K.map ν.rangeRestrict : Set ν.range) := he ▸ hU.preimage continuous_subtype_val
  have hupc : IsCompact (K.map ν.rangeRestrict : Set ν.range) := hk.image hr
  have : LocallyCompactSpace ν.range := hupc.locallyCompactSpace_of_mem_nhds_of_group
    (hup.mem_nhds (K.map ν.rangeRestrict).one_mem)
  have hq : IsOpenQuotientMap ν.rangeRestrict :=
    ⟨ν.rangeRestrict_surjective, hr, ν.rangeRestrict.isOpenMap_of_sigmaCompact
      ν.rangeRestrict_surjective hr⟩
  have : SecondCountableTopology ν.range := Topology.IsOpenQuotientMap.secondCountableTopology hq
  have : IsClosed (C.subgroupOf ν.range : Set ν.range) :=
    hq.isQuotientMap.isCoinducing.isClosed_preimage.mp hJ
  have hL := isOpen_map_chartMultiplierProjection ν C K hU
  have hY := isClosed_chartCentralizerImage hc hν hτ hJ hk hL hsep
  refine ⟨exists_isChartClassFamily ν C B' τ x hc, ?_⟩
  intro μP μT hp hv ht
  obtain ⟨hrP, hrT, hi'⟩ := hi.forall_haar hτ μP μT
  obtain ⟨M, hM⟩ := exists_chartOrbitalDisintegration ν C K τ x.val μP μT hν hτ ho hk hL hY hv
  exact ⟨M, fun f F hF => hM.classSum hc hν hτ hτK ho hk hL hsep hF (hs f F hF)
    (hi' _ M.ambient_compatible F)⟩

end Langlands.BaseChange.Unitary
