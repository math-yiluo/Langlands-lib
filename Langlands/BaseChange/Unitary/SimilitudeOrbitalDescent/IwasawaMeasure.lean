import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.Iwasawa
import Langlands.Representation.Plancherel.LeviInvariantIwasawaExchange
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology

/-! # Iwasawa coordinates for the Haar measure of an unramified similitude group

Every similitude is a product `m u k` of a standard Levi element, an element of the
standard parabolic radical and an element of the hyperspecial subgroup `K`. The volume-one
Haar measure of the similitude group is the image of the product of the volume-one Haar
measures of the Levi, of the radical and of `K` under `(m, u, k) ↦ m u k`. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Langlands.BaseChange.Unitary

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

section Factorization

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Every similitude is a product of a standard Levi element, a radical element and an
element of the hyperspecial subgroup. -/
theorem exists_levi_radical_K (g : C.G) :
    ∃ m : C.standardLevi P, ∃ x : C.parabolicRadical P, ∃ k ∈ C.K.subgroup,
      g = m.val * x.val * k := by
  obtain ⟨k, hk, htri⟩ := C.exists_mem_K_upperTriangular g
  have hp : g * k ∈ C.standardParabolic P := by
    rw [C.mem_standardParabolic_iff P]
    intro w i j hij
    exact htri w ((P.blocks w).lt_of_coordinateBlock_lt hij)
  let p : C.standardParabolic P := ⟨g * k, hp⟩
  let m := C.parabolicLevi P p
  have hm : m.val ∈ C.standardParabolic P := C.standardLevi_le_standardParabolic P m.property
  have hx : m.val⁻¹ * (g * k) ∈ C.parabolicRadical P := by
    rw [C.mem_parabolicRadical_iff_parabolicLevi P]
    refine ⟨(C.standardParabolic P).mul_mem (inv_mem hm) hp, ?_⟩
    have he : (⟨m.val⁻¹ * (g * k), (C.standardParabolic P).mul_mem (inv_mem hm) hp⟩ :
        C.standardParabolic P) = (⟨m.val, hm⟩ : C.standardParabolic P)⁻¹ * p := rfl
    rw [he, map_mul, map_inv, C.parabolicLevi_of_mem_standardLevi P m, inv_mul_cancel]
  refine ⟨m, ⟨_, hx⟩, k⁻¹, inv_mem hk, ?_⟩
  change g = m.val * (m.val⁻¹ * (g * k)) * k⁻¹
  group

/-- A product of a Levi element and a radical element is integral exactly when both
factors are. -/
theorem levi_mul_radical_mem_K_iff (m : C.standardLevi P) (x : C.parabolicRadical P) :
    m.val * x.val ∈ C.K.subgroup ↔ m.val ∈ C.K.subgroup ∧ x.val ∈ C.K.subgroup := by
  constructor
  · intro h
    have hmx : m.val * x.val ∈ C.standardParabolic P :=
      (C.standardParabolic P).mul_mem (C.standardLevi_le_standardParabolic P m.property)
        (C.parabolicRadical_le_standardParabolic P x.property)
    have hL := C.parabolicLevi_mem_K P ⟨m.val * x.val, hmx⟩ h
    rw [C.parabolicLevi_mul_radical P m.property x.property] at hL
    refine ⟨hL, ?_⟩
    have he : x.val = m.val⁻¹ * (m.val * x.val) := by group
    rw [he]
    exact C.K.subgroup.mul_mem (inv_mem hL) h
  · rintro ⟨hm, hx⟩
    exact C.K.subgroup.mul_mem hm hx

end Factorization

section Measure

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem leviHaar_eq :
    C.leviHaar P = Measure.haarMeasure (levelPositiveCompacts (C.leviLevel P)) := rfl

instance isHaarMeasure_leviHaar : (C.leviHaar P).IsHaarMeasure := by
  rw [leviHaar_eq]
  infer_instance

instance regular_leviHaar : (C.leviHaar P).Regular := by
  rw [leviHaar_eq]
  infer_instance

instance secondCountableTopology_standardLevi : SecondCountableTopology (C.standardLevi P) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance sigmaFinite_leviHaar : SigmaFinite (C.leviHaar P) := by
  rw [leviHaar_eq]
  infer_instance

theorem leviHaar_level : C.leviHaar P {m | m.val ∈ C.K.subgroup} = 1 := by
  rw [leviHaar_eq]
  exact Measure.haarMeasure_self

theorem parabolicRadicalHaar_K_inter :
    C.parabolicRadicalHaar P {x | x.val ∈ C.K.subgroup} = 1 := by
  rw [parabolicRadicalHaar_eq]
  exact Measure.haarMeasure_self

theorem measurableSet_K : MeasurableSet (C.K.subgroup : Set C.G) :=
  C.K.openSubgroup.isOpen.measurableSet

/-- The volume-one Haar measure on the hyperspecial subgroup. -/
def compactHaar : Measure C.K.subgroup := C.normalizedHaar.comap Subtype.val

instance isProbabilityMeasure_compactHaar : IsProbabilityMeasure C.compactHaar := by
  constructor
  have h := comap_subtype_coe_apply C.measurableSet_K C.normalizedHaar Set.univ
  rw [Set.image_univ, Subtype.range_coe] at h
  exact h.trans C.normalizedHaar_K

theorem integral_compactHaar (f : C.G → ℂ) :
    ∫ k : C.K.subgroup, f k.val ∂C.compactHaar =
      ∫ k in (C.K.subgroup : Set C.G), f k ∂C.normalizedHaar :=
  integral_subtype_comap C.measurableSet_K f

/-- The Iwasawa multiplication map `(m, (x, k)) ↦ m x k`. -/
def iwasawaMul (p : C.standardLevi P × (C.parabolicRadical P × C.K.subgroup)) : C.G :=
  p.1.val * (p.2.1.val * p.2.2.val)

theorem continuous_iwasawaMul : Continuous (C.iwasawaMul P) :=
  (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- The volume-one Haar measure is the image of the product of the volume-one Haar
measures of the standard Levi, of the radical and of the hyperspecial subgroup. -/
theorem normalizedHaar_eq_map_iwasawaMul :
    C.normalizedHaar = ((C.leviHaar P).prod
      ((C.parabolicRadicalHaar P).prod C.compactHaar)).map (C.iwasawaMul P) := by
  have hMW : C.standardLevi P ≤ Subgroup.normalizer (C.parabolicRadical P : Set C.G) :=
    fun m hm => C.mem_normalizer_parabolicRadical P hm
  have hfac (g : C.G) : ∃ m : C.standardLevi P, ∃ x : C.parabolicRadical P,
      ∃ k ∈ C.K.subgroup, g = (m : C.G) * x * k := C.exists_levi_radical_K P g
  have hsplit (m : C.standardLevi P) (x : C.parabolicRadical P) :
      (m : C.G) * x ∈ C.K.subgroup ↔ (m : C.G) ∈ C.K.subgroup ∧ (x : C.G) ∈ C.K.subgroup :=
    C.levi_mul_radical_mem_K_iff P m x
  have hmul := (C.continuous_iwasawaMul P).measurable
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hmul,
    Plancherel.LeviInvariantIwasawaExchange.lintegral_eq_iwasawa hMW C.measurableSet_K hfac
      hsplit (C.leviHaar_level P) (C.parabolicRadicalHaar_K_inter P) f hf,
    ← lintegral_subtype_comap C.measurableSet_K]
  have h3 : Measurable (fun q : C.K.subgroup × (C.standardLevi P × C.parabolicRadical P) =>
      f ((q.2.1 : C.G) * q.2.2 * q.1)) :=
    hf.comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_subtype_val.comp continuous_fst)).measurable
  have h2 : Measurable (fun q : C.K.subgroup × C.standardLevi P =>
      ∫⁻ x, f ((q.2 : C.G) * x * q.1) ∂C.parabolicRadicalHaar P) := by
    have : Measurable (fun q : (C.K.subgroup × C.standardLevi P) × C.parabolicRadical P =>
        f ((q.1.2 : C.G) * q.2 * q.1.1)) :=
      hf.comp (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).measurable
    exact this.lintegral_prod_right'
  change ∫⁻ k, ∫⁻ m, ∫⁻ x, f ((m : C.G) * x * k) ∂C.parabolicRadicalHaar P ∂C.leviHaar P
      ∂C.compactHaar = _
  rw [lintegral_lintegral_swap h2.aemeasurable, lintegral_prod (fun p => f (C.iwasawaMul P p)) (hf.comp hmul).aemeasurable]
  refine lintegral_congr fun m => ?_
  have h4 : Measurable (fun q : C.parabolicRadical P × C.K.subgroup =>
      f (C.iwasawaMul P (m, q))) :=
    hf.comp ((C.continuous_iwasawaMul P).comp (continuous_const.prodMk continuous_id)).measurable
  have h5 : Measurable (fun q : C.K.subgroup × C.parabolicRadical P =>
      f ((m : C.G) * q.2 * q.1)) :=
    hf.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)).measurable
  rw [lintegral_prod _ h4.aemeasurable, lintegral_lintegral_swap h5.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun k => ?_
  change f ((m : C.G) * x * k) = f ((m : C.G) * ((x : C.G) * k))
  rw [mul_assoc]

end Measure

end SimilitudeModel

end Langlands.BaseChange.Unitary
