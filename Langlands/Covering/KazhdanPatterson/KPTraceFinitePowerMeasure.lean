import Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof
import Langlands.Covering.KazhdanPatterson.KPCoefficientScalarMeasure
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.LocalField.SmallUnitRoots

/-! # Haar pushforwards under nested powers at a finite place -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open MeasureTheory ValuativeRel
open scoped ENNReal NNReal
open private integralUnitEquiv from Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof
open private exists_haar_restrict_range from Langlands.Covering.KazhdanPatterson.KPCoefficientScalarMeasure

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n d q : ℕ}
local notation "U" => FML.unitGroup F
set_option quotPrecheck false
local notation "P" => fun k : ℕ => (powMonoidHom (α := Fˣ) k).range

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem unit_relIndex (hd : 0 < d) :
    (P d).relIndex U = (powMonoidHom (α := (FML.ringOfIntegers F)ˣ) d).range.index := by
  let e := integralUnitEquiv (F := F)
  have he : (P d).subgroupOf U = (powMonoidHom (α := (FML.ringOfIntegers F)ˣ) d).range.map
      (e : (FML.ringOfIntegers F)ˣ →* U) := by
    ext z
    constructor
    · rintro ⟨x,hx⟩
      change x ^ d = z.val at hx
      have hu : x ∈ U := mem_unitGroup_of_pow_mem hd.ne' (hx.symm ▸ z.property)
      obtain ⟨u,hu'⟩ := e.surjective ⟨x,hu⟩
      refine ⟨u ^ d,⟨u,rfl⟩,?_⟩
      change e (u ^ d) = z
      rw [map_pow,hu']
      exact Subtype.ext hx
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨(e x).val, congrArg Subtype.val (map_pow e x d).symm⟩
  rw [Subgroup.relIndex,he,Subgroup.index_map_equiv]

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

set_option maxHeartbeats 800000 in
theorem kpTrace_map_pow (μ : Measure Fˣ) [μ.IsHaarMeasure] (hd : 0 < d) :
    μ.map (fun a => a ^ d) = ((P d).relIndex U : ℝ≥0∞) • μ.restrict (P d : Set Fˣ) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  let f : Fˣ →* Fˣ := powMonoidHom d
  obtain ⟨hk,ho⟩ := LocalField.powerMapProperties_units_field F hd.ne'
  have hof : IsOpenMap f := ho
  have hp : IsProperMap f.rangeRestrict := by
    apply Global.isProperMap_groupHom_of_finiteKernel (p := f.rangeRestrict)
      ((continuous_pow d).subtype_mk _) (hof.subtype_mk _) f.rangeRestrict_surjective
    have he : (f.rangeRestrict.ker : Set Fˣ) = {a : Fˣ | a ^ d = 1} := by
      ext x
      rw [SetLike.mem_coe,MonoidHom.mem_ker,Subtype.ext_iff]
      rfl
    rw [he]
    exact Set.finite_coe_iff.mp hk
  obtain ⟨ν,hν,hmap⟩ := exists_haar_restrict_range f hof hp μ
  let t := Measure.haarScalarFactor ν μ
  have hνμ : ν = t • μ := Measure.isMulLeftInvariant_eq_smul _ _
  have hu : IsOpen (U : Set Fˣ) := by
    have hs : IsOpen {x : F | valuation F x = 1} := by
      simpa only [Valuation.restrict_eq_one_iff] using
        (Valuation.isOpen_sphere (v := valuation F) one_ne_zero)
    rw [show (U : Set Fˣ) = Units.val ⁻¹' {x : F | valuation F x = 1} by
      ext x; exact Valuation.mem_unitGroup_iff F (valuation F) x]
    exact hs.preimage Units.continuous_val
  have hc := BaseChange.isCompact_unitGroup F
  have hu' : f ⁻¹' (U : Set Fˣ) = U := by
    ext x
    exact ⟨mem_unitGroup_of_pow_mem hd.ne',fun hx => (U).pow_mem hx _⟩
  have hi := hu.inter (show IsOpen (f.range : Set Fˣ) from hof.isOpen_range)
  have he := Haar.relIndex_mul_measure μ U (U ⊓ f.range) hc hu hi inf_le_left
  rw [Subgroup.inf_relIndex_left] at he
  have hmass := congrArg (fun m : Measure Fˣ => m (U : Set Fˣ)) hmap
  rw [Measure.restrict_apply hu.measurableSet,Measure.map_apply (show Continuous f from continuous_pow d).measurable
    hu.measurableSet,hu',hνμ,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at hmass
  have hne := (hi.measure_pos μ ⟨1,(U).one_mem,f.range.one_mem⟩).ne'
  have hfin := (measure_mono (show (U : Set Fˣ) ∩ (f.range : Set Fˣ) ⊆ U from Set.inter_subset_left)).trans_lt
    (hc.measure_lt_top (μ := μ))
  have ht : (t : ℝ≥0∞) = (f.range.relIndex U : ℝ≥0∞) := by
    apply (ENNReal.mul_left_inj hne hfin.ne).mp
    exact hmass.trans he.symm
  rw [hνμ,Measure.restrict_smul] at hmap
  change μ.map f = (f.range.relIndex U : ℝ≥0∞) • μ.restrict (f.range : Set Fˣ)
  rw [← hmap,← ht]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
theorem kpTrace_preimage_powers (hn : 0 < n) (hζ : (primitiveRoots n F).Nonempty) (h : n = d * q) :
    (fun x : Fˣ => x ^ q) ⁻¹' (P n : Set Fˣ) = (P d : Set Fˣ) := by
  let ζ := (((mem_primitiveRoots hn).mp hζ.choose_spec).isUnit hn.ne').unit
  have hprim : IsPrimitiveRoot ζ n := ((mem_primitiveRoots hn).mp hζ.choose_spec).isUnit_unit hn.ne'
  have hq : NeZero q := ⟨fun he => by simp [he] at h; exact hn.ne' h⟩
  ext x
  constructor
  · rintro ⟨a,ha⟩
    change a ^ n = x ^ q at ha
    have hm : (x / a ^ d) ^ q = 1 := by rw [div_pow,← pow_mul,← h,ha,div_self']
    obtain ⟨j,_,hj⟩ := (IsPrimitiveRoot.pow hn hprim h).eq_pow_of_mem_rootsOfUnity hm
    refine ⟨ζ ^ j * a,?_⟩
    change (ζ ^ j * a) ^ d = x
    rw [mul_pow,← pow_mul,mul_comm j,pow_mul,hj,div_mul_cancel]
  · rintro ⟨a,rfl⟩
    exact ⟨a,show a ^ n = (a ^ d) ^ q by rw [← pow_mul,h]⟩

/-- Comparison of the power pushforwards with the same scalar Haar measure. -/
def KPTraceFinitePowerMeasureStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [MeasurableSpace Fˣ] [BorelSpace Fˣ] {n d q : ℕ},
    0 < n → (primitiveRoots n F).Nonempty → n = d * q → ∀ (μ : Measure Fˣ) [μ.IsHaarMeasure],
    μ.map (fun a => a ^ n) = ENNReal.ofReal ((d : ℝ) / LocalField.residueNormalizedAbsoluteValue F (d : F)) •
      (μ.map (fun a => a ^ q)).restrict ((powMonoidHom (α := Fˣ) n).range : Set Fˣ)

theorem kpTraceFinitePowerMeasure : KPTraceFinitePowerMeasureStatement := by
  intro F _ _ _ _ _ _ _ n d q hn hζ h μ _
  have hd : 0 < d := Nat.pos_of_dvd_of_pos ⟨q,h⟩ hn
  have : NeZero d := ⟨hd.ne'⟩
  have hcard := (IsPrimitiveRoot.pow hn ((mem_primitiveRoots hn).mp hζ.choose_spec)
    (h.trans (mul_comm _ _))).card_rootsOfUnity
  have hi := (kpLocalUnitPowerIndex F d (Nat.cast_ne_zero.mpr hd.ne')).2.2.1
  erw [hcard] at hi
  have hm : Measurable (fun a : Fˣ => a ^ q) := (continuous_pow q).measurable
  have hs : MeasurableSet ((powMonoidHom (α := Fˣ) n).range : Set Fˣ) :=
    (localFieldUnitPowers n (Nat.cast_ne_zero.mpr hn.ne' : (n : F) ≠ 0)).isOpen.measurableSet
  have he := congrArg (fun ν : Measure Fˣ => ν.map (fun a => a ^ q)) (kpTrace_map_pow μ hd)
  rw [Measure.map_map hm (continuous_pow d).measurable,Measure.map_smul _ hm.aemeasurable,
    unit_relIndex hd] at he
  erw [← hi,ENNReal.ofReal_natCast, Measure.restrict_map hm hs,kpTrace_preimage_powers hn hζ h]
  rw [← he]
  congr 1
  funext a
  simp only [Function.comp_apply,← pow_mul,h]

end Langlands.KazhdanPatterson
