import Langlands.JacquetLanglands.DivisionCentralizerHaarTransport
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Equal center-quotient masses for associated local centralizer measures -/

noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 1600

namespace Langlands.JacquetLanglands

open MeasureTheory MeasureTheory.Measure _root_.Topology
open Langlands.BaseChange Langlands.TraceFormula Langlands.QuotientIntegration

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : Type u} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [IsTopologicalRing D] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Dˣ] [BorelSpace Dˣ]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ] {g : G} {x : Dˣ}

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option hygiene false in
local notation "ZG" => (Subgroup.center G).subgroupOf (glCentralizer g)
set_option hygiene false in
local notation "ZD" => (Subgroup.center Dˣ).subgroupOf (divisionCentralizer x)

variable (η : Measure Fˣ) [η.IsHaarMeasure] [η.IsMulRightInvariant]
  (hn : 0 < n)

local instance scalarCenterMeasure_rightInvariant_split :
    (Measure.map (splitCentralizerScalars g hn) η).IsMulRightInvariant :=
  isMulRightInvariant_map (splitCentralizerScalars g hn) η

local instance scalarCenterMeasure_rightInvariant_division :
    (Measure.map (divisionCentralizerScalars x) η).IsMulRightInvariant :=
  isMulRightInvariant_map (divisionCentralizerScalars x) η

/-- Compatible quotient measures for associated regular centralizer Haar measures, with
one scalar Haar measure on the two centers, have the same positive finite total mass. -/
theorem exists_equal_mass_centralizerQuotients (h : Corresponds F D g x)
    (μ : Measure (glCentralizer g)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (divisionCentralizer x)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hμν : IsDivisionAssociatedMeasure g x μ ν) :
    ∃ (a : Measure (LeftQuotient ZG)) (b : Measure (LeftQuotient ZD)),
      IsCompatible ZG μ (Measure.map (splitCentralizerScalars g hn) η) a ∧
      IsCompatible ZD ν (Measure.map (divisionCentralizerScalars x) η) b ∧
      a Set.univ = b Set.univ ∧ a Set.univ ≠ 0 ∧ a Set.univ ≠ ⊤ := by
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let := units_t2Space F D
  let := units_locallyCompactSpace F D
  let hCG := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
  let hCD := isClosed_twistedCentralizer (MonoidHom.id Dˣ) continuous_id x
  let : LocallyCompactSpace (glCentralizer g) := hCG.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer g) := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace (divisionCentralizer x) := hCD.locallyCompactSpace
  have hZG : IsClosed (ZG : Set (glCentralizer g)) := by
    change IsClosed (Subtype.val ⁻¹' (Subgroup.center G : Set G))
    apply IsClosed.preimage continuous_subtype_val
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace ZG := hZG.locallyCompactSpace
  let : SecondCountableTopology ZG := IsEmbedding.subtypeVal.secondCountableTopology
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let sG := splitCentralizerScalars g hn
  let sD := divisionCentralizerScalars (F := F) x
  let e := h.centralizerEquiv
  let eZ := sG.symm.trans sD
  have heZ (z : ZG) : (eZ z).val = e z.val := by
    obtain ⟨a, rfl⟩ := sG.surjective z
    change (sD (sG.symm (sG a))).val = e (sG a).val
    rw [sG.symm_apply_apply]
    exact (h.centralizerEquiv_apply_splitCentralizerScalars hn a).symm
  have heMem (y : glCentralizer g) : e y ∈ ZD ↔ y ∈ ZG := by
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := eZ.surjective (⟨e y, hy⟩ : ZD)
      have heq : e z.val = e y := (heZ z).symm.trans (congrArg Subtype.val hz)
      rw [← e.injective heq]
      exact z.property
    · intro hy
      have hz : (eZ ⟨y, hy⟩).val = e y := heZ ⟨y, hy⟩
      rw [← hz]
      exact (eZ ⟨y, hy⟩).property
  let eQ : LeftQuotient ZG ≃ₜ LeftQuotient ZD := Homeomorph.Quotient.congr e.toHomeomorph (by
    intro a b
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ ZG ↔ e b * (e a)⁻¹ ∈ ZD
    simpa only [map_mul, map_inv] using (heMem (b * a⁻¹)).symm)
  have heQ (y : glCentralizer g) : eQ (Quotient.mk _ y) = Quotient.mk _ (e y) := rfl
  let ηG : Measure ZG := Measure.map sG η
  let ηD : Measure ZD := Measure.map sD η
  let : ηG.IsHaarMeasure := sG.isHaarMeasure_map η
  let : ηG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ηG
  obtain ⟨a, ha⟩ := compatibleMeasureExists ZG hZG μ ηG
  let b : Measure (LeftQuotient ZD) := Measure.map eQ a
  have hη : Measure.map eZ ηG = ηD := by
    have heZm : Measurable (⇑eZ) := eZ.continuous.measurable
    have hsGm : Measurable (⇑sG) := sG.continuous.measurable
    change Measure.map eZ (Measure.map sG η) = _
    rw [Measure.map_map heZm hsGm]
    have heq : (⇑eZ) ∘ (⇑sG) = sD := by
      funext a
      change sD (sG.symm (sG a)) = sD a
      rw [sG.symm_apply_apply]
    rw [heq]
  have hν : Measure.map e μ = ν := h.map_centralizerEquiv_of_associated μ ν hμν
  have hchange (ζ : Measure ZD) [ζ.IsMulRightInvariant] (hζ : ζ = ηD)
      (hB : IsCompatible ZD (Measure.map e μ) ζ b) : IsCompatible ZD ν ηD b := by
    subst ζ
    rw [← hν]
    exact hB
  let : (Measure.map eZ ηG).IsMulRightInvariant := isMulRightInvariant_map eZ ηG
  have hb : IsCompatible ZD ν ηD b := by
    exact hchange _ hη (isCompatible_map_equiv e ZG ZD eZ heZ eQ heQ μ ηG a ha)
  have hmass : a Set.univ = b Set.univ := by
    change a Set.univ = Measure.map eQ a Set.univ
    rw [Measure.map_apply eQ.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
  let : CompactSpace (LeftQuotient ZD) :=
    compactSpace_divisionSubgroup_centerQuotient (F := F) _ hCD (center_le_centralizer x)
  let : b.Regular := hb.regular
  refine ⟨a, b, ha, hb, hmass, Measure.measure_univ_ne_zero.mpr ha.nonzero, ?_⟩
  rw [hmass]
  exact isCompact_univ.measure_lt_top.ne

end Langlands.JacquetLanglands
