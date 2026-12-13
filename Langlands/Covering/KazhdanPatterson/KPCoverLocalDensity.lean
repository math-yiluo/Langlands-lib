import Langlands.Covering.KazhdanPatterson.KPAffineSliceRegular
import Langlands.Covering.KazhdanPatterson.KPCoverPrincipalWindow
import Langlands.Covering.KazhdanPatterson.KPCentralizerUnimodularity
import Langlands.Covering.KazhdanPatterson.KPRegularSliceStabilizer
import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentSlice
import Langlands.BaseChange.TwistedCharacter.SemisimpleFixedAlgebra
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensity
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity

/-! # Local orbital density on a principal window in a finite cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula _root_.Topology
open BaseChange HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

/-- Vanishing on every orbit above the regular set of the algebra, with measures
compatible with a fixed ambient Haar measure. -/
def KPRegularOrbitalVanishing (F : Type*) [Field F] {R E : Type*} [Ring R] [Algebra F R]
    [FiniteDimensional F R] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [MeasurableSpace E] [BorelSpace E] (π : E →* Rˣ) (μ : Measure E) (f : SchwartzBruhat E) : Prop :=
  ∀ y : E, (π y : R) ∈ regularSet F R →
    let C := twistedCentralizer (MonoidHom.id E) y
    letI : MeasurableSpace (LeftQuotient C) := borel _
    letI : BorelSpace (LeftQuotient C) := ⟨rfl⟩
    ∀ (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
      (ν : Measure (LeftQuotient C)), IsCompatible C μ μC ν → orbitalIntegral y ν f = 0

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)} {s : σ.Extension}
  (B : KPPrincipalWindow (F := F) σ D s)

local notation "g" => projection σ s
local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra α
local notation "p" => kpCentralizerUnits (F := F) σ s
local notation "H" => Subgroup.centralizer (Singleton.singleton s)
local notation "χ" => fixedUnitCommutatorCharacter (F := F) σ s
local notation "m" => kpTranslatedSlice s B.lift

omit [CharZero F] [CompleteSpace R] [FiniteDimensional F R] in
theorem range_kpCentralizerUnits_eq_ker (σ : CentralTwoCocycle Rˣ A) (s : σ.Extension) :
    (kpCentralizerUnits (F := F) σ s).range = (fixedUnitCommutatorCharacter (F := F) σ s).ker := by
  ext u
  rw [mem_range_kpCentralizerUnits_iff, MonoidHom.mem_ker]
  constructor
  · rintro ⟨a, ha, he⟩
    exact (fixedUnitCommutatorCharacter_eq_one_iff σ s u a he).mpr ha
  · intro hu
    obtain ⟨a, ha⟩ := projection_surjective σ (Units.map (adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))).val.toMonoidHom u)
    exact ⟨a, (fixedUnitCommutatorCharacter_eq_one_iff σ s u a ha).mp hu, ha⟩

/-- A regular parameter in a principal window gives a lift of a regular element. -/
theorem KPPrincipalWindow.regular (hg : (Algebra.lmul F R (g : R)).IsSemisimple)
    (x : B.domain) (hx : x.val ∈ regularSet F S) : (projection σ (m x) : R) ∈ regularSet F R := by
  let := D.topology
  let C := groupSliceConjugation m
  have ho : IsOpen (range (projection σ ∘ C)) := by
    rw [Set.range_comp]
    exact D.isOpenMap_projection _ B.clopen_range.isOpen
  have he := range_projection_kpTranslatedSlice σ s B.lift B.projects
  rw [he] at ho
  have hi : (interior (conjugationSaturation (kpAffineSlice g '' B.domain))).Nonempty := by
    have hv : IsOpenEmbedding (Units.val : Rˣ → R) := Units.isOpenEmbedding_val
    have hs := interior_maximal (image_preimage_subset Units.val _) (hv.isOpenMap _ ho)
    apply Set.Nonempty.mono hs
    rw [← he]
    exact ⟨_, _, mem_range_self (f := projection σ ∘ C) (1, x), rfl⟩
  rw [kpTranslatedSlice, map_mul, Units.val_mul, B.projects]
  exact kpAffineSlice_regular g hg (fun y => B.transport y y) hi x hx

variable [Finite A] [IsSemisimpleRing R] [TotallyDisconnectedSpace R]

set_option maxHeartbeats 1500000 in
/-- On the clopen saturation of a principal window through a semisimple lift,
regular orbital vanishing implies vanishing against every invariant distribution. -/
theorem KPPrincipalWindow.localDensity (hg : (Algebra.lmul F R (g : R)).IsSemisimple)
    (hα : Module.End.IsSemisimple (α).toLinearMap)
    (hcount : @SecondCountableTopology σ.Extension D.topology) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
      (f : SchwartzBruhat σ.Extension), support (f : σ.Extension → ℂ) ⊆ kpSliceSaturation s B.lift →
      KPRegularOrbitalVanishing F (projection σ) μ f →
      ∀ Δ : Distribution σ.Extension, Distribution.IsConjugationInvariant Δ → Δ f = 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ _ _ f hf hv Δ hΔ
  let : ProperSpace R := FiniteDimensional.proper F R
  have hval : IsOpenEmbedding (Units.val : Rˣ → R) := Units.isOpenEmbedding_val
  have : LocallyCompactSpace Rˣ := hval.locallyCompactSpace
  have : TotallyDisconnectedSpace Rˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have := D.totallyDisconnectedSpace
  have := D.locallyCompactSpace
  have hH : IsClosed (H : Set σ.Extension) := Set.isClosed_centralizer {s}
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let : ProperSpace S := FiniteDimensional.proper F S
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hα
  let : MeasurableSpace Sˣ := borel _
  let : BorelSpace Sˣ := ⟨rfl⟩
  have hS : IsOpenEmbedding (Units.val : Sˣ → S) := Units.isOpenEmbedding_val
  let : LocallyCompactSpace Sˣ := hS.locallyCompactSpace
  let : SecondCountableTopology Sˣ := hS.isEmbedding.secondCountableTopology
  let ν : Measure Sˣ := haar
  let μH : Measure H := haar
  have hp := continuous_kpCentralizerUnits (F := F) σ s D
  have ho := isOpenMap_kpCentralizerUnits (F := F) σ s D
  have : ν.IsMulRightInvariant := unitGroupUnimodularity F S ν
  have : μH.IsMulRightInvariant := kpCentralizer_isMulRightInvariant σ s hp ho μH ν
  have hm : Continuous m := continuous_const.mul B.continuous_lift
  refine distribution_eq_zero_on_groupSlice_of_orbitalVanishing F m (H).subtype p
    hH.isClosedEmbedding_subtypeVal hp ho (χ).ker (range_kpCentralizerUnits_eq_ker σ s)
    (Abelianization.commutator_subset_ker χ) B.clopen B.clopen_range hm B.open_map B.inv B.fibers
    (lieAlgebraSubgroupRegularOrbitalDensity F S) μ μH ?_ f hf ?_ Δ hΔ
  · intro x hx ρ _
    exact kpSliceStabilizer_isMulRightInvariant σ s x.val hp hx
      (show 0 < Nat.card A from Nat.card_pos).ne' (fun _ => pow_card_eq_one') ρ
  · intro x hx
    exact hv (m x) (B.regular hg x hx)

end Langlands.KazhdanPatterson
