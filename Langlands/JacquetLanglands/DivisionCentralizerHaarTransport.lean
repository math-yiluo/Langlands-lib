import Langlands.JacquetLanglands.DivisionRegularTransfer
import Langlands.JacquetLanglands.ScalarCenters
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Group.LeftQuotientInversion

/-! # Compatible scalar measures on corresponding regular centralizers -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory MeasureTheory.Measure _root_.Topology
open Langlands.BaseChange Langlands.TraceFormula Langlands.QuotientIntegration

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : Type u} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [IsTopologicalRing D] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Dˣ] [BorelSpace Dˣ]
  {g : G} {x : Dˣ}

/-- Every associated pair of Haar measures is transported by the scalar-preserving
centralizer isomorphism. All topological group isomorphisms of these centralizers
preserve the largest compact open subgroups, hence the Haar normalization. -/
theorem Corresponds.map_centralizerEquiv_of_associated [CharZero F]
    (h : Corresponds F D g x)
    (μ : Measure (glCentralizer g)) [μ.IsHaarMeasure]
    (ν : Measure (divisionCentralizer x)) [ν.IsHaarMeasure]
    (hμν : IsDivisionAssociatedMeasure g x μ ν) : Measure.map h.centralizerEquiv μ = ν := by
  obtain ⟨e, -, he⟩ := hμν
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let := units_t2Space F D
  let := units_locallyCompactSpace F D
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : SecondCountableTopology D :=
    (coordinateHomeomorph F D (Module.finBasis F D)).secondCountableTopology
  let : SecondCountableTopology Dˣ :=
    (finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := D)).isEmbedding.secondCountableTopology
  let hcG := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
  let hcD := isClosed_twistedCentralizer (MonoidHom.id Dˣ) continuous_id x
  let : LocallyCompactSpace (glCentralizer g) := hcG.locallyCompactSpace
  let : LocallyCompactSpace (divisionCentralizer x) := hcD.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer g) := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (divisionCentralizer x) := IsEmbedding.subtypeVal.secondCountableTopology
  let kG := regularCentralizer_hasLargestCompactOpenSubgroup F n g h.1.1
  let kD := divisionCentralizer_hasLargestCompactOpenSubgroup F D h.2.1
  have hμ : μ = haarScalarFactor μ kG.haar • kG.haar := isMulLeftInvariant_eq_smul μ kG.haar
  have he₀ : AEMeasurable (⇑h.centralizerEquiv) kG.haar :=
    h.centralizerEquiv.continuous.measurable.aemeasurable
  have he' : AEMeasurable (⇑e) kG.haar := e.continuous.measurable.aemeasurable
  calc
    Measure.map h.centralizerEquiv μ = haarScalarFactor μ kG.haar • kD.haar := by
      conv_lhs => rw [hμ]
      rw [Measure.map_smul _ he₀, kG.map_haar kD h.centralizerEquiv]
    _ = Measure.map e μ := by
      conv_rhs => rw [hμ]
      rw [Measure.map_smul _ he', kG.map_haar kD e]
    _ = ν := he

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Dˣ] [BorelSpace Dˣ] in
/-- The full center lies in every ordinary centralizer. -/
theorem center_le_centralizer {Y : Type*} [Group Y] (r : Y) :
    Subgroup.center Y ≤ twistedCentralizer (MonoidHom.id Y) r := by
  intro z hz
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  exact ((Subgroup.mem_center_iff.mp hz) r).symm

/-- Scalar units in the centralizer of a split element. -/
def splitCentralizerScalars (g : G) (hn : 0 < n) :
    Fˣ ≃ₜ* (Subgroup.center G).subgroupOf (glCentralizer g) :=
  (splitScalarCenter hn).trans
    (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (center_le_centralizer g)).symm

/-- Scalar units in the centralizer of a division unit. -/
def divisionCentralizerScalars (x : Dˣ) :
    Fˣ ≃ₜ* (Subgroup.center Dˣ).subgroupOf (divisionCentralizer x) :=
  (divisionScalarCenter F D).trans
    (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (center_le_centralizer x)).symm

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Dˣ] [BorelSpace Dˣ] in
/-- The canonical map of corresponding centralizers preserves the scalar inclusions. -/
theorem Corresponds.centralizerEquiv_apply_splitCentralizerScalars [CharZero F]
    (h : Corresponds F D g x) (hn : 0 < n) (a : Fˣ) :
    h.centralizerEquiv (splitCentralizerScalars g hn a).val =
      (divisionCentralizerScalars x a).val := by
  apply Subtype.ext
  exact h.centralizerEquiv_apply_scalar a

include F in
omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Dˣ] [BorelSpace Dˣ] in
/-- A closed subgroup of the division unit group containing the center has compact
quotient by the center restricted to that subgroup. -/
theorem compactSpace_divisionSubgroup_centerQuotient
    (H : Subgroup Dˣ) (hH : IsClosed (H : Set Dˣ)) (hZ : Subgroup.center Dˣ ≤ H) :
    CompactSpace (LeftQuotient ((Subgroup.center Dˣ).subgroupOf H)) := by
  let := continuousInv₀_division F D
  obtain ⟨p, C, hp, hC, hC₀, hcover⟩ := exists_isCompact_zpow_smul_mem F D
  let K : Set Dˣ := Units.val ⁻¹' C
  have hK : IsCompact K := Units.isEmbedding_val₀.isInducing.isCompact_preimage' hC (by
    intro a ha
    have ha₀ : a ≠ 0 := fun h => hC₀ (h ▸ ha)
    exact ⟨Units.mk0 a ha₀, rfl⟩)
  let T : Set H := Subtype.val ⁻¹' K
  have hT : IsCompact T := hH.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  refine Induction.compactSpace_leftQuotient_of_compact_representatives _ hT fun x => ?_
  obtain ⟨j, hj⟩ := hcover x.val.val x.val.ne_zero
  let a := divisionScalarCenter F D (Units.mk0 (p ^ j) (zpow_ne_zero _ hp))
  let z : (Subgroup.center Dˣ).subgroupOf H := ⟨⟨a.val, hZ a.property⟩, a.property⟩
  refine ⟨(z⁻¹).val, (z⁻¹).property, z.val * x, ?_, ?_⟩
  · change algebraMap F D (p ^ j) * x.val.val ∈ C
    rwa [← Algebra.smul_def]
  · change x = z.val⁻¹ * (z.val * x)
    rw [inv_mul_cancel_left]

end Langlands.JacquetLanglands
