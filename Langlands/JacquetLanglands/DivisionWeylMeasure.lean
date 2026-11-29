import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient
import Langlands.JacquetLanglands.DivisionWeylHaarLocal

/-! # The Weyl measure on the regular locus of division units -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Measure Set _root_.Topology
open Langlands.BaseChange Langlands.QuotientIntegration
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

namespace DivisionWeylTorus

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- Conjugacy of two rational tori by a division unit. -/
def IsConjugate (T U : DivisionWeylTorus F D) : Prop :=
  ∃ x : Dˣ, T.val.map (MulAut.conj x).toMonoidHom = U.val

/-- Exactly one representative for each conjugacy class of rational tori. -/
def IsRepresentativeSet (S : Set (DivisionWeylTorus F D)) : Prop :=
  ∀ T : DivisionWeylTorus F D, ∃! U : DivisionWeylTorus F D, U ∈ S ∧ T.IsConjugate U

theorem isConjugate_equivalence : Equivalence (IsConjugate (F := F) (D := D)) := by
  refine ⟨fun T => ⟨1, ?_⟩, fun {T U} h => ?_, fun {T U V} h h' => ?_⟩
  · ext x
    simp [Subgroup.mem_map]
  · obtain ⟨g, hg⟩ := h
    refine ⟨g⁻¹, ?_⟩
    rw [← hg, Subgroup.map_map]
    ext x
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [mul_assoc] using hy
    · intro hx
      exact ⟨x, hx, by group⟩
  · obtain ⟨g, hg⟩ := h
    obtain ⟨k, hk⟩ := h'
    refine ⟨k * g, ?_⟩
    rw [← hk, ← hg, Subgroup.map_map]
    congr 1
    ext x
    simp [MulAut.conj_apply, mul_assoc]

theorem exists_representativeSet (F D : Type u) [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] :
    ∃ S : Set (DivisionWeylTorus F D), IsRepresentativeSet S := by
  let s : Setoid (DivisionWeylTorus F D) := ⟨_, isConjugate_equivalence⟩
  refine ⟨range (fun q : Quotient s => q.out), fun T => ?_⟩
  refine ⟨(Quotient.mk s T).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · exact Setoid.symm (Quotient.mk_out (s := s) T)
  · rintro U ⟨⟨q, rfl⟩, hU⟩
    have hq : q = Quotient.mk s T := by
      rw [← Quotient.out_eq q]
      exact Quotient.sound (Setoid.symm hU)
    rw [hq]

/-- Every torus contains the center of the unit group. -/
theorem center_le (T : DivisionWeylTorus F D) : Subgroup.center Dˣ ≤ T.val := by
  obtain ⟨g, -, hg⟩ := T.property
  rw [← hg, divisionCentralizer_eq_centralizer]
  exact Subgroup.center_le_centralizer _

theorem nonempty_range_orbitMap (T : DivisionWeylTorus F D) : (range T.orbitMap).Nonempty := by
  obtain ⟨g, hg, hT⟩ := T.property
  let t : T.regularPoints := ⟨⟨g, hT ▸ self_mem_divisionCentralizer g⟩, hg⟩
  exact ⟨_, ⟨(leftQuotientMap T.val 1, t), rfl⟩⟩

variable [TopologicalSpace D] [IsTopologicalGroup Dˣ]

/-- Conjugation is continuous on the left-coset quotient times the regular torus. -/
theorem continuous_orbitMap (T : DivisionWeylTorus F D) : Continuous T.orbitMap := by
  apply ((leftQuotient_isOpenQuotientMap T.val).prodMap
    (IsOpenQuotientMap.id (X := T.regularPoints))).continuous_comp_iff.mp
  change Continuous (fun p : Dˣ × T.regularPoints => p.1⁻¹ * p.2.val.val * p.1)
  exact (continuous_fst.inv.mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).mul continuous_fst

variable [MeasurableSpace Dˣ]

omit [IsTopologicalGroup Dˣ] in
/-- Left Haar measure on the commutative torus is right invariant. -/
theorem haar_isMulRightInvariant (T : DivisionWeylTorus F D) (μT : Measure T.val)
    [μT.IsHaarMeasure] : μT.IsMulRightInvariant := by
  refine ⟨fun x => ?_⟩
  rw [show (· * x) = (x * ·) from funext fun y => T.val_mul_comm y x, map_mul_left_eq_self]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsModuleTopology F D] [BorelSpace Dˣ]

include F in
omit [Algebra.IsCentral F D] [IsTopologicalGroup Dˣ] [MeasurableSpace Dˣ]
  [CharZero F] [BorelSpace Dˣ] in
/-- The division unit group with its module topology is second countable. -/
theorem units_secondCountableTopology : SecondCountableTopology Dˣ := by
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : SecondCountableTopology D :=
    (coordinateHomeomorph F D (Module.finBasis F D)).isEmbedding.secondCountableTopology
  exact (finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := D)).isEmbedding.secondCountableTopology

omit [CharZero F] in
/-- The torus Haar measure and the ambient Haar measure admit a compatible left quotient measure. -/
theorem exists_compatible (T : DivisionWeylTorus F D) (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant] :
    ∃ ν : Measure (LeftQuotient T.val), IsCompatible T.val μ μT ν := by
  let : IsTopologicalRing D := isTopologicalRing F D
  let : T2Space Dˣ := units_t2Space F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : SecondCountableTopology Dˣ := units_secondCountableTopology (F := F)
  let : LocallyCompactSpace T.val := T.isClosed_subgroup.locallyCompactSpace
  let : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT
  let : μ.IsMulRightInvariant := divisionUnits_haar_rightInvariant F D μ
  exact compatibleMeasureExists T.val T.isClosed_subgroup μ μT

/-- The range of the division Weyl map is open. -/
theorem isOpen_range_orbitMap (T : DivisionWeylTorus F D) (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μ μT ν) :
    IsOpen (range T.orbitMap) := by
  let : IsTopologicalRing D := isTopologicalRing F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : SecondCountableTopology Dˣ := units_secondCountableTopology (F := F)
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μ.IsMulRightInvariant := divisionUnits_haar_rightInvariant F D μ
  choose W hW hopen hbranch hmap using T.exists_orbitMap_localPushforward μ μT ν hν
  have heq : range T.orbitMap = ⋃ x, range (fun z : W x => T.orbitMap z.val) := by
    ext g
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_iUnion.mpr ⟨p, ⟨⟨p, hW p⟩, rfl⟩⟩
    · intro hg
      obtain ⟨x, z, rfl⟩ := mem_iUnion.mp hg
      exact ⟨z.val, rfl⟩
  rw [heq]
  exact isOpen_iUnion fun x => (hbranch x).isOpen_range

/-- On the image of one torus the weighted pushforward is the ambient Haar measure
    multiplied by the rational Weyl order. -/
theorem map_weightedOrbitMeasure (T : DivisionWeylTorus F D) (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μ μT ν) :
    (T.weightedOrbitMeasure ν μT).map T.orbitMap =
      (Nat.card T.RationalWeylGroup : ℝ≥0∞) • μ.restrict (range T.orbitMap) := by
  let : IsTopologicalRing D := isTopologicalRing F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : SecondCountableTopology Dˣ := units_secondCountableTopology (F := F)
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μ.IsMulRightInvariant := divisionUnits_haar_rightInvariant F D μ
  let : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology T.regularPoints := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (LeftQuotient T.val) :=
    (leftQuotient_isOpenQuotientMap T.val).secondCountableTopology
  apply Analysis.map_eq_smul_restrict_range_of_locally T.orbitMap (T.weightedOrbitMeasure ν μT) μ
    T.continuous_orbitMap.measurable ?_ T.natCard_rationalWeylGroup_pos
    (fun _ hg => T.natCard_orbitFiber hg)
  intro p
  obtain ⟨W, hp, ho, he, hm⟩ := T.exists_orbitMap_localPushforward μ μT ν hν p
  exact ⟨W, hp, ho, he.measurableEmbedding, hm⟩

/-- Division Weyl integration in measure form, for any choice of rational torus representatives. -/
theorem measureDecomposition (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (S : Set (DivisionWeylTorus F D)) (hS : IsRepresentativeSet S)
    (μT : ∀ T : S, Measure T.val.val) [∀ T : S, (μT T).IsHaarMeasure]
    [∀ T : S, (μT T).IsMulRightInvariant]
    (ν : ∀ T : S, Measure (LeftQuotient T.val.val))
    (hν : ∀ T : S, IsCompatible T.val.val μ (μT T) (ν T)) :
    Countable S ∧ μ.restrict {g | IsRegular F D g} = Measure.sum fun T : S =>
      (Nat.card T.val.RationalWeylGroup : ℝ≥0∞)⁻¹ •
        (T.val.weightedOrbitMeasure (ν T) (μT T)).map T.val.orbitMap := by
  let : SecondCountableTopology Dˣ := units_secondCountableTopology (F := F)
  let A (T : S) := range T.val.orbitMap
  have hA (T : S) : IsOpen (A T) := T.val.isOpen_range_orbitMap μ (μT T) (ν T) (hν T)
  have hpart (g : Dˣ) (hg : IsRegular F D g) :
      ∃! T : DivisionWeylTorus F D, T ∈ S ∧ g ∈ range T.orbitMap := by
    simp_rw [mem_range_orbitMap_iff _ hg]
    exact hS ⟨divisionCentralizer g, g, hg, rfl⟩
  have hcover : ⋃ T : S, A T = {g | IsRegular F D g} := by
    ext g
    constructor
    · intro hg
      obtain ⟨T, p, rfl⟩ := mem_iUnion.mp hg
      exact T.val.isRegular_orbitMap p
    · intro hg
      obtain ⟨T, hT, _⟩ := hpart g hg
      exact mem_iUnion.mpr ⟨⟨T, hT.1⟩, hT.2⟩
  have hdis : Pairwise (fun T U : S => Disjoint (A T) (A U)) := by
    intro T U hne
    refine disjoint_left.mpr fun {g} hgT hgU => hne (Subtype.ext ?_)
    have hg : g ∈ ⋃ T : S, A T := mem_iUnion.mpr ⟨T, hgT⟩
    rw [hcover] at hg
    obtain ⟨_, _, huh⟩ := hpart g hg
    exact (huh T.val ⟨T.property, hgT⟩).trans (huh U.val ⟨U.property, hgU⟩).symm
  have hcount : Countable S := hdis.countable_of_isOpen_disjoint hA fun T =>
    T.val.nonempty_range_orbitMap
  refine ⟨hcount, ?_⟩
  rw [← hcover, Measure.restrict_iUnion hdis (fun T => (hA T).measurableSet)]
  congr 1
  funext T
  have hn : (Nat.card T.val.RationalWeylGroup : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast T.val.natCard_rationalWeylGroup_pos.ne'
  rw [T.val.map_weightedOrbitMeasure μ (μT T) (ν T) (hν T), smul_smul,
    ENNReal.inv_mul_cancel hn (by simp), one_smul]

end DivisionWeylTorus

end Langlands.JacquetLanglands
