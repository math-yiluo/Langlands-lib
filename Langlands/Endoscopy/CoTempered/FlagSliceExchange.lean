import Langlands.Endoscopy.CoTempered.FlagSliceModulus

/-! # Exchange of the two radical integrals for an equal pair of compact orbit masses -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.SliceChart
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration FlagLiftProducts
universe g
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M : Subgroup G} {P Q : LeviParabolic M} {K : OpenSubgroup G}

/-- Multiplication charts in both directions of the same wall. Only the
complement in the target radical has to be stable under the Levi. -/
structure Charts (P Q : LeviParabolic M) where
  front : SliceChart P.N Q.N
  back : SliceChart Q.N P.N
  stable : Stable P Q front

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (hK : IsCompact (K : Set G)) (cov : CoveredPair P Q) (c : ℝ≥0)
attribute [local instance] domainMeasurable domainBorel pairMeasurable pairBorel
local notation "ξ" => flagVolume K hK P.N Q.N P.closed Q.closed cov.1 cov.2 c
local notation "μₚ" => subgroupCompactOpenHaar K hK P.N P.closed
local notation "μq" => subgroupCompactOpenHaar K hK Q.N Q.closed
local notation "μ₀" => c⁻¹ • sourceIntersectionHaar K hK P.N Q.N P.closed Q.closed

omit [SecondCountableTopology G] in
private theorem measured_pair (D : SliceChart P.N Q.N) (ν : Measure D.X)
    (hq : MeasurePreserving (factorQuotientHomeomorph (P.N.subgroupOf Q.N) Subtype.val D.chart D.mul)
      ν ξ) : MeasurePreserving (fun x : D.X => Quotient.mk _ x.val) ν (pairVolume hK P Q cov c) := by
  have h : MeasurePreserving (pairChart P.N Q.N) (ξ) (pairVolume hK P Q cov c) :=
    ⟨(pairChart P.N Q.N).measurable,rfl⟩
  exact h.comp hq

omit [SecondCountableTopology G] [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] [BorelSpace G]
    [TopologicalSpace G] in
private theorem map_ambient {X : Type g} [MeasurableSpace X] {U : Subgroup G}
    {μ : Measure U} {ν : Measure X} {f : X → U} (hf : MeasurePreserving f ν μ) :
    μ.map Subtype.val = ν.map (fun x => (f x : G)) := by
  rw [← hf.map_eq,Measure.map_map measurable_subtype_coe hf.measurable]
  rfl

/-- The two measured slices and all three product identities use the same
intersection measure, normalized by the reciprocal of the compact orbit mass. -/
theorem Charts.exchange (D : Charts P Q) (hc : c ≠ 0) (hM : IsClosed (M : Set G))
    (right : (subgroupCompactOpenHaar K hK M hM).IsMulRightInvariant)
    (splitP : ∀ p : P.P, (p : G) ∈ K → (P.split.projection p : G) ∈ K)
    (splitQ : ∀ p : Q.P, (p : G) ∈ K → (Q.split.projection p : G) ∈ K)
    (sq : SquaredModulusCompatibility P.split P.closed Q.split Q.closed) :
    ExchangeVolumes K.toSubgroup P Q (pairVolume hK P Q cov c)
      (pairVolume hK Q P ⟨cov.2,cov.1⟩ c) := by
  let := hM.locallyCompactSpace
  let := P.closed.locallyCompactSpace
  let := Q.closed.locallyCompactSpace
  let := D.front.closed.locallyCompactSpace
  let := D.back.closed.locallyCompactSpace
  have hi : IsClosed (P.N.subgroupOf Q.N : Set Q.N) := P.closed.preimage continuous_subtype_val
  let := hi.locallyCompactSpace
  let := sourceSubgroupHaar_rightInvariant_of_cover K hK Q.N Q.closed cov.2
  let : SecondCountableTopology M := TopologicalSpace.Subtype.secondCountableTopology (M : Set G)
  let : SecondCountableTopology P.N := TopologicalSpace.Subtype.secondCountableTopology (P.N : Set G)
  let : SecondCountableTopology Q.N := TopologicalSpace.Subtype.secondCountableTopology (Q.N : Set G)
  let : SecondCountableTopology D.front.X := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology D.back.X := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (P.N.subgroupOf Q.N) := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨ν,hν,_,hq,hab,hba⟩ := D.front.measuredBoth hK P.closed Q.closed cov.1 cov.2 c hc
  obtain ⟨ν',hν',_,hq',hac,_⟩ := D.back.measuredBoth hK Q.closed P.closed cov.2 cov.1 c hc
  have hs := swap_preserving hK P.closed Q.closed c
  have hrev := hac.comp (hs.prod (MeasurePreserving.id ν'))
  refine ExchangeVolumes.of_exchange (μM := subgroupCompactOpenHaar K hK M hM)
    (μP := μₚ) (μQ := μq) (ν₀ := μ₀) (ν := ν) (ν' := ν') {
      splitP := splitP
      splitQ := splitQ
      source := unimodular P cov.1
      target := unimodular Q cov.2
      massP := subgroupCompactOpenHaar_mass _ _ _ _
      massQ := subgroupCompactOpenHaar_mass _ _ _ _
      massM := subgroupCompactOpenHaar_mass _ _ _ _
      common := fun z => z.val.val
      mem := fun z => ⟨z.property,z.val.property⟩
      front := ⟨Subtype.val,measured_pair hK cov c D.front ν hq⟩
      back := ⟨Subtype.val,measured_pair hK ⟨cov.2,cov.1⟩ c D.back ν' hq'⟩
      ha := measurable_subtype_coe.comp measurable_subtype_coe
      hb := measurable_subtype_coe.comp measurable_subtype_coe
      hc := measurable_subtype_coe.comp measurable_subtype_coe
      hab := map_ambient hab
      hba := map_ambient hba
      hac := map_ambient hrev
      δ := fun m => (modulus Q m : ℝ≥0)
      cV := fun m => (modulus Q m : ℝ≥0) / (common P Q m : ℝ≥0)
      ρ := fun m => (common P Q m : ℝ≥0)
      measurable := ?_
      mul := fun m m' => congrArg Units.val (map_mul (modulus Q) m m')
      compact := compact Q hK
      radical := radical Q (μq)
      slice := slice P Q hK cov c hc D.front D.stable ν hq
      ratio := fun m => mul_div_cancel₀ _ (Units.ne_zero (common P Q m))
      half := half P Q sq }
  exact (ENNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_modulus Q))).measurable

include cov in
/-- The same exchange for a function of ordered pairs that takes the same
nonzero value on the two directions of this wall. -/
theorem Charts.volumes_exchange (D : Charts P Q) (m : LeviParabolic M → LeviParabolic M → ℝ≥0)
    (hc : m P Q ≠ 0) (symm : m P Q = m Q P) (hM : IsClosed (M : Set G))
    (right : (subgroupCompactOpenHaar K hK M hM).IsMulRightInvariant)
    (splitP : ∀ p : P.P, (p : G) ∈ K → (P.split.projection p : G) ∈ K)
    (splitQ : ∀ p : Q.P, (p : G) ∈ K → (Q.split.projection p : G) ∈ K)
    (sq : SquaredModulusCompatibility P.split P.closed Q.split Q.closed) :
    ExchangeVolumes K.toSubgroup P Q (volumes hK m P Q) (volumes hK m Q P) := by
  rw [volumes_eq hK m cov,volumes_eq hK m (show CoveredPair Q P from ⟨cov.2,cov.1⟩),← symm]
  exact D.exchange hK cov _ hc hM right splitP splitQ sq

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.SliceChart
