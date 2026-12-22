import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanRiemannSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.NormOneIdeleClass
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "d" => Global.diagonal F
local notation "v" => IdeleAbsoluteValue.full F
local notation "P" => principalAdeles F

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
local notation "I" => normOneIdeles F
local notation "Γ" => normOnePrincipal F

/-- A norm-one idèle regarded as an adèle. -/
def jordanNormOneValue (u : I) : A := u.val.val

theorem continuous_jordanNormOneValue : Continuous (jordanNormOneValue F) :=
  Units.continuous_val.comp continuous_subtype_val

theorem jordanNormOneValue_injective : Function.Injective (jordanNormOneValue F) :=
  fun _ _ h => Subtype.ext (Units.ext h)

/-- Nonzero rational numbers indexed as principal norm-one idèles. -/
def jordanPrincipalEquiv : Fˣ ≃ (↥Γ) :=
  Equiv.ofBijective (fun a => ⟨⟨diagonalUnits F a,IdeleAbsoluteValue.full_diagonalUnits F a⟩,
    ⟨a,rfl⟩⟩) (by
      constructor
      · intro a b h
        apply Units.ext
        apply NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F
        exact congrArg (fun y : Γ => jordanNormOneValue F y.val) h
      · rintro ⟨y,a,ha⟩
        exact ⟨a,Subtype.ext (Subtype.ext ha)⟩)

private local instance : Countable Fˣ := Units.val_injective.countable

private local instance : Countable (↥(normOnePrincipal F)) :=
  (jordanPrincipalEquiv F).surjective.countable

private theorem principal_mem (a : Γ) : jordanNormOneValue F a.val ∈ P := by
  obtain ⟨q,rfl⟩ := (jordanPrincipalEquiv F).surjective a
  exact ⟨q.val,rfl⟩

theorem isDiscrete_normOnePrincipal : IsDiscrete (Γ : Set (↥I)) := by
  have : DiscreteTopology (P) := principalAdeles_discreteTopology F
  let e : (↥Γ) → (↥P) := fun q => ⟨jordanNormOneValue F q.val,principal_mem F q⟩
  have he : Continuous e := ((continuous_jordanNormOneValue F).comp
    continuous_subtype_val).subtype_mk _
  exact ⟨DiscreteTopology.of_continuous_injective he (fun _ _ h =>
    Subtype.ext (jordanNormOneValue_injective F (congrArg Subtype.val h)))⟩

private theorem compact_representatives : ∃ C : Set (↥I), IsCompact C ∧
    ∀ u : I, ∃ a : Γ, a.val * u ∈ C := by
  obtain ⟨C,hC,hsub,hcover⟩ := exists_isCompact_fundamentalSet F
  have hind : _root_.Topology.IsInducing ((↑) : (↥I) → Ideles F) :=
    _root_.Topology.IsInducing.subtypeVal
  refine ⟨_,(hind.isCompact_preimage_iff (fun y hy => ⟨⟨y,hsub hy⟩,rfl⟩)).mpr hC,?_⟩
  intro u
  obtain ⟨a,ha⟩ := hcover u u.property
  exact ⟨jordanPrincipalEquiv F a,ha⟩

/-- Properness on the norm-one fibre follows from the two global lattices. -/
theorem isCompact_preimage_jordanNormOneValue {K : Set A} (hK : IsCompact K) :
    IsCompact (jordanNormOneValue F ⁻¹' K) := by
  obtain ⟨C,hC,hcover⟩ := compact_representatives F
  have : DiscreteTopology (P) := principalAdeles_discreteTopology F
  have hP : IsDiscrete (P : Set A) := ⟨inferInstance⟩
  let m : A × (↥I) → A := fun p => p.1 * jordanNormOneValue F p.2⁻¹
  have hm : Continuous m := continuous_fst.mul ((continuous_jordanNormOneValue F).comp
    continuous_snd.inv)
  let e : (↥Γ) → A := fun a => jordanNormOneValue F a.val
  have he : Function.Injective e := (jordanNormOneValue_injective F).comp Subtype.val_injective
  let T := e ⁻¹' (m '' (K ×ˢ C) ∩ (P : Set A))
  have ht : T.Finite := (((hK.prod hC).image hm).inter_right (principalAdeles_isClosed F)).finite
    (hP.mono inter_subset_right) |>.preimage he.injOn
  have hB := (ht.isCompact.prod hC).image (show Continuous (fun p : (↥Γ) × (↥I) =>
    p.1.val * p.2) from (continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  refine hB.of_isClosed_subset (hK.isClosed.preimage (continuous_jordanNormOneValue F)) ?_
  intro u hu
  obtain ⟨a,ha⟩ := hcover u
  refine ⟨(a⁻¹,a.val * u),⟨?_,ha⟩,inv_mul_cancel_left a.val u⟩
  refine ⟨⟨(jordanNormOneValue F u,a.val * u),⟨hu,ha⟩,?_⟩,principal_mem F _⟩
  change u.val.val * ((a.val * u)⁻¹).val.val = (a.val⁻¹).val.val
  rw [← Units.val_mul,← Subgroup.coe_mul,mul_inv_rev,mul_inv_cancel_left]

variable [SecondCountableTopology (Ideles F)]
private local instance : SecondCountableTopology (↥(normOneIdeles F)) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩

/-- Normalize norm-one Haar measure by the principal lattice. -/
theorem exists_jordanNormOneHaar [LocallyCompactSpace (Ideles F)] :
    ∃ (ν : Measure (↥I)) (B : Set (↥I)), IsHaarMeasure ν ∧ IsFundamentalDomain Γ B ν ∧ ν B = 1 := by
  have hI : IsClosed (I : Set (Ideles F)) := isClosed_singleton.preimage (v).continuous
  have : LocallyCompactSpace (I) := hI.locallyCompactSpace
  obtain ⟨C,hC,hcover⟩ := compact_representatives F
  obtain ⟨B,hB,hsub,huniq⟩ := LeftCosetSpace.exists_measurable_fundamentalDomain_subset
    (Γ) (isDiscrete_normOnePrincipal F) hC.measurableSet hcover
  let ν : Measure (↥I) := haar
  have hb : ∀ μ : Measure (↥I), IsFundamentalDomain Γ B μ := fun μ =>
    IsFundamentalDomain.mk' hB.nullMeasurableSet huniq
  have h₁ := (hb ν).measure_ne_zero (NeZero.ne ν)
  have h₂ : ν B ≠ ⊤ := (measure_mono hsub |>.trans_lt hC.measure_lt_top).ne
  refine ⟨(ν B)⁻¹ • ν,B,IsHaarMeasure.smul ν (ENNReal.inv_ne_zero.mpr h₂)
    (ENNReal.inv_ne_top.mpr h₁),hb _,?_⟩
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h₁ h₂]

end Langlands.KazhdanPatterson.RankTwoMoments
