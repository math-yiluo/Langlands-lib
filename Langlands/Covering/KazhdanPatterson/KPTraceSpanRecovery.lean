import Langlands.Covering.KazhdanPatterson.KPCoverDensityRecovery
import Langlands.Covering.KazhdanPatterson.KPDescendedTraceSpan
import Langlands.Covering.KazhdanPatterson.KPTracePushforward

/-! # Finite trace span near a semisimple lift -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- A common finite-dimensional space for the restrictions of the characters
of irreducibles with nonzero vectors fixed by `U`. -/
def KPLevelTraceFinite {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (U : OpenSubgroup H) (V : Set H) : Prop :=
  ∃ E : Submodule ℂ (Module.Dual ℂ (SchwartzBruhat.supportedIn V)), FiniteDimensional ℂ E ∧
    ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ H W) (hπ : IsAdmissible π),
    π.IsIrreducible → fixedVectors π U.toSubgroup ≠ ⊥ →
    (Character.distribution ν π hπ).comp (SchwartzBruhat.supportedIn V).subtype ∈ E

variable {F : Type u} {C₀ : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup C₀] [CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {κ : CentralTwoCocycle Aˣ C₀} {D : LocalSplitData (projection κ)} {s : κ.Extension}

open BaseChange.CompactCharacterBound JacquetLanglands
open scoped _root_.Topology

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension
local notation "Γ" => MonoidHom.ker (fixedUnitCommutatorCharacter (F := F) κ s)

private theorem common_clopen_slice (B : CoverSemisimpleSlice (F := F) κ D s)
    [IsSemisimpleRing S] :
    ∃ C : Set S, IsClopen C ∧ (0 : S) ∈ C ∧ C ⊆ B.domain ∧
      ∀ (u : Sˣ) (y : S), y ∈ C ↔ conjugationHomeomorph u y ∈ C := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · refine ⟨univ, isClopen_univ, mem_univ _, ?_, fun _ _ => Iff.rfl⟩
    intro y _
    rw [Subsingleton.elim y 0]
    exact B.zero_mem
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (B.isOpen_domain.mem_nhds B.zero_mem)
    have hzero : (Algebra.lmul F S (0 : S)).IsSemisimple := by
      rw [map_zero]
      exact Module.End.isSemisimple_zero
    obtain ⟨C, hC, hC0, hInv, hConj⟩ :=
      exists_clopen_neighborhood_conjugate_into_slice (0 : S) hzero hε
    refine ⟨C, hC, hC0, ?_, fun u y => ⟨hInv u y, fun hy => ?_⟩⟩
    · intro y hy
      obtain ⟨u, z, hz, he⟩ := hConj y hy
      apply (B.conj_mem_iff u y).mp
      apply hball
      rw [he, zero_add, mem_ball, dist_zero_right]
      exact hz
    · have h := hInv u⁻¹ _ hy
      rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h

/-- Local finiteness at a semisimple lift, uniformly for one open subgroup. -/
def HasCoverTraceSpanRecovery (D : LocalSplitData (projection κ)) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (U : OpenSubgroup G), Module.End.IsSemisimple (α).toLinearMap →
    ∃ V : Set G, IsOpen V ∧ s ∈ V ∧ KPLevelTraceFinite.{v, uW} ν U V

variable [Finite C₀] [IsSemisimpleRing A] [IsUltrametricDist A] [ProperSpace A]
  [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

set_option maxHeartbeats 7600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coverTraceSpanRecovery (L : CoverExponentialChart κ D) :
    HasCoverTraceSpanRecovery.{u, v, uW} (F := F) (s := s) D := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro hcount _ _ ν _ _ U hs
  let : ProperSpace S := FiniteDimensional.proper F S
  let ρ : AdditiveHaarMeasure S := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨B⟩ := exists_coverSemisimpleSlice (F := F) κ D s L hs
  have hΓo : IsOpen (Γ : Set Sˣ) := isOpen_fixedUnitCommutatorCharacter_ker κ s D
  have hΓi : (Γ).FiniteIndex := Subgroup.finiteIndex_ker _
  have hΓc : commutator Sˣ ≤ Γ := Abelianization.commutator_subset_ker _
  let : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace B.domain := B.isOpen_domain.locallyCompactSpace
  let ξ := ρ.measure.comap (Subtype.val : B.domain → S)
  let : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ρ.measure
    continuous_subtype_val B.isOpen_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : ξ.IsOpenPosMeasure := IsOpenPosMeasure.comap ρ.measure B.isOpen_domain.isOpenEmbedding_subtypeVal
  let y₀ : B.domain := ⟨0, B.zero_mem⟩
  have he : B.conjugation (1, y₀) = s := by
    simp only [CoverSemisimpleSlice.conjugation, y₀, B.lift_zero, one_mul, inv_one, mul_one]
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hs
  have hPair : IsInvariantPairing (adjointFixedTracePairing α) :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hs,
      adjointFixedTracePairing_conjugation α⟩
  obtain ⟨P, hP⟩ := coverSemisimpleDescentPushforward B hcount ρ.measure ν
  obtain ⟨C, hC, h₀, hCB, hStable⟩ := common_clopen_slice B
  obtain ⟨q, hq, hq₁, hqU, W, hW, htr⟩ :=
    B.descendedTraceSpan.{u, v, uW} ρ ν U Γ C (coverSmallLiftConjugation (F := F) L)
      hs hΓo hΓi hΓc hC h₀
  let j := B.normSlice hq hq₁ hqU
  have hj := B.isOpenEmbedding_normSlice hq hq₁ hqU
  have hy : y₀ ∈ range j := by
    refine ⟨1, Subtype.ext ?_⟩
    exact sub_self (1 : S)
  obtain ⟨V, hV, hmem, R, hR⟩ := exists_kpTestSection hP B.continuous_conjugation
    (isOpen_univ.prod hj.isOpen_range) (show (1, y₀) ∈ (univ : Set G) ×ˢ range j from ⟨trivial, hy⟩)
  obtain ⟨E, hE, htransfer⟩ := kpTraceSpan_of_section hj hR (Distribution.ofMeasure ν) W hW
  refine ⟨V, hV, he ▸ hmem, E, hE, ?_⟩
  intro X _ _ π hπ hirr hFix
  let Δ := Character.distribution ν π hπ
  have hval : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  have : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  have : TotallyDisconnectedSpace Aˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨T, hT, hInv⟩ := coverSemisimpleDescentDistribution B hcount ρ.measure ν Δ P hP
    (distribution_isConjugationInvariant ν π hπ)
    (pairingHaarPreservation (adjointFixedTracePairing α) ρ.measure hPair)
  let T₀ := Distribution.clopenCutoff hC hCB T
  obtain ⟨_, hAgree, hcut⟩ := Distribution.clopenCutoff_spec hC hCB T
  refine htransfer Δ T hT (htr π hπ P T T₀ hirr hFix hP hT ?_ (hAgree B.isOpen_domain))
  intro a ha
  unfold T₀
  rw [hcut (conjugationHomeomorph a) (B.sliceHomeomorph a) (fun _ => rfl) (hStable a),
    hInv ⟨a, ha⟩]

end Langlands.KazhdanPatterson
