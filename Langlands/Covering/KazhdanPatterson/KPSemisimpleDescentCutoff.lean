import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentDistribution
import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentPushforward
import Langlands.BaseChange.TwistedCharacter.SemisimpleFixedAlgebra
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleClopenNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution

/-! # An invariant cutoff for the lifted semisimple descent -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function MeasureTheory Measure Metric Set _root_.Topology
open BaseChange HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)} {s : σ.Extension}
  (B : CoverSemisimpleSlice (F := F) σ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra α
local notation "Γ" => MonoidHom.ker (fixedUnitCommutatorCharacter (F := F) σ s)

private theorem exists_clopen_invariant_slice [IsSemisimpleRing S] :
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

/-- Semisimple descent of an invariant distribution, with a clopen cutoff that extends
the slice distribution to a commutator-kernel invariant distribution on the fixed algebra. -/
def HasCoverSemisimpleDescentCutoff [MeasurableSpace S] (ν : Measure S) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI : MeasurableSpace σ.Extension := borel _
  letI : BorelSpace σ.Extension := ⟨rfl⟩
  ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Δ : Distribution σ.Extension), Distribution.IsConjugationInvariant Δ →
    ∃ (P : SchwartzBruhat (σ.Extension × B.domain) →ₗ[ℂ] SchwartzBruhat σ.Extension)
      (T : Distribution B.domain) (C : Set S) (hC : IsClopen C) (hCB : C ⊆ B.domain),
      (0 : S) ∈ C ∧
      SchwartzBruhat.IsTestPushforward (μ.prod (ν.comap Subtype.val)) μ B.conjugation P ∧
      Δ.comp P = Distribution.tensor (Distribution.ofMeasure μ) T ∧
      IsSubgroupConjugationInvariant Γ (Distribution.clopenCutoff hC hCB T)

variable [CompleteSpace R] [IsSemisimpleRing R] [IsUltrametricDist R] [SecondCountableTopology R]
  [LocallyCompactSpace R] [TotallyDisconnectedSpace R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]

theorem coverSemisimpleDescentCutoff
    (hcount : @SecondCountableTopology σ.Extension D.topology)
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [ν.IsAddHaarMeasure]
    (hs : Module.End.IsSemisimple (α).toLinearMap) :
    HasCoverSemisimpleDescentCutoff B ν := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  let : MeasurableSpace σ.Extension := borel σ.Extension
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ _ Δ hΔ
  have hval : IsOpenEmbedding (Units.val : Rˣ → R) := Units.isOpenEmbedding_val
  have : LocallyCompactSpace Rˣ := hval.locallyCompactSpace
  have : TotallyDisconnectedSpace Rˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let : ProperSpace S := FiniteDimensional.proper F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace B.domain := B.isOpen_domain.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (ν.comap (Subtype.val : B.domain → S)) :=
    IsFiniteMeasureOnCompacts.comap' ν continuous_subtype_val
      B.isOpen_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hs
  have hPair : IsInvariantPairing (adjointFixedTracePairing α) :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hs,
      adjointFixedTracePairing_conjugation α⟩
  obtain ⟨P, hP⟩ := coverSemisimpleDescentPushforward B hcount ν μ
  obtain ⟨T, hT, hInv⟩ := coverSemisimpleDescentDistribution B hcount ν μ Δ P hP hΔ
    (pairingHaarPreservation (adjointFixedTracePairing α) ν hPair)
  obtain ⟨C, hC, h0, hCB, hStable⟩ := exists_clopen_invariant_slice B
  refine ⟨P, T, C, hC, hCB, h0, hP, hT, fun u hu => ?_⟩
  obtain ⟨_, _, hcut⟩ := Distribution.clopenCutoff_spec hC hCB T
  rw [hcut (conjugationHomeomorph u) (B.sliceHomeomorph u) (fun _ => rfl) (hStable u),
    hInv ⟨u, hu⟩]

end Langlands.KazhdanPatterson
