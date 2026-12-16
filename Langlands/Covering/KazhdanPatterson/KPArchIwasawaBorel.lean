import Langlands.Global.RankinSelberg.ComplexLocalIwasawa
import Langlands.Representation.Archimedean.ComplexDuality.UnitaryHaar
import Langlands.Group.GL.UpperUnipotentEntryCoordinates

/-! # Positive complex triangular group in diagonal-first coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Global.RankinSelbergGlobal.ComplexLocalIwasawa
open Langlands.Global.RankinSelbergGlobal.ComplexLocalWhittakerGauge (logTorus)
open scoped Matrix.Norms.Operator

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "N" => Langlands.GeneralLinear.upperUnipotent k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "A" => Fin k → ℝ

lemma logTorus_zero : logTorus (0 : A) = 1 := by
  have h := logTorus_add (0 : A) 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma kpart_one : kpart (1 : G) = 1 := by
  simpa [logTorus_zero] using kpart_iwasawa (1 : N) 0 1

lemma kpart_logTorus_mul (t : A) (g : G) : kpart (logTorus t * g) = kpart g := by
  rw [torus_mul_eq, kpart_iwasawa]

/-- The subgroup of upper triangular matrices with positive real diagonal,
characterized by their left action on the unitary factor. -/
def positiveBorel (k : ℕ) : Subgroup (Langlands.GeneralLinear k ℂ) where
  carrier := {b | ∀ g, kpart (b * g) = kpart g}
  one_mem' g := by rw [one_mul]
  mul_mem' := by
    intro a b ha hb g
    rw [mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha g
    simpa only [mul_inv_cancel_left] using (ha (a⁻¹ * g)).symm

local notation "B" => positiveBorel k

theorem bpart_mem (g : G) : bpart g ∈ B := by
  intro h
  have he : bpart g = (npart g : G) * logTorus (alpha g) :=
    mul_right_cancel ((bpart_mul_kpart g).trans (npart_mul_logTorus_mul_kpart g).symm)
  rw [he, mul_assoc, kpart_unipotent_mul, kpart_logTorus_mul]

theorem mem_positiveBorel_iff {g : G} : g ∈ B ↔ kpart g = 1 := by
  constructor
  · intro hg
    simpa only [mul_one, kpart_one] using hg 1
  · intro h
    simpa only [bpart, h, Subgroup.coe_one, inv_one, mul_one] using bpart_mem g

theorem isClosed_positiveBorel (k : ℕ) :
    IsClosed (positiveBorel k : Set (Langlands.GeneralLinear k ℂ)) := by
  have he : (positiveBorel k : Set (Langlands.GeneralLinear k ℂ)) = {g | kpart g = 1} :=
    Set.ext fun _ => mem_positiveBorel_iff
  rw [he]
  exact isClosed_eq continuous_kpart continuous_const

/-- Projection along the compact right factor. -/
def borelProjection (g : G) : B := ⟨bpart g, bpart_mem g⟩

theorem continuous_borelProjection : Continuous (borelProjection (k := k)) :=
  continuous_bpart.subtype_mk _

@[simp] theorem borelProjection_coe (b : B) : borelProjection (b : G) = b := by
  apply Subtype.ext
  change bpart (b : G) = _
  rw [bpart, mem_positiveBorel_iff.mp b.property, Subgroup.coe_one, inv_one, mul_one]

theorem borelProjection_mul (b : B) (g : G) :
    borelProjection ((b : G) * g) = b * borelProjection g := by
  apply Subtype.ext
  change bpart ((b : G) * g) = (b : G) * bpart g
  rw [bpart, bpart, b.property g, mul_assoc]

theorem borelProjection_mul_kpart (g : G) : (borelProjection g : G) * (kpart g : G) = g :=
  bpart_mul_kpart g

theorem isCompact_preimage_borelProjection {s : Set B} (hs : IsCompact s) :
    IsCompact (borelProjection ⁻¹' s) := by
  let m := fun p : B × K => (p.1 : G) * (p.2 : G)
  have hm : Continuous m := by unfold m; fun_prop
  apply ((hs.prod isCompact_univ).image hm).of_isClosed_subset
    (hs.isClosed.preimage continuous_borelProjection)
  intro g hg
  exact ⟨(borelProjection g, kpart g), ⟨hg, Set.mem_univ _⟩, borelProjection_mul_kpart g⟩

def torusUnipotent (t : A) (u : N) : B :=
  ⟨logTorus t * (u : G), by
    intro g
    rw [mul_assoc, kpart_logTorus_mul, kpart_unipotent_mul]⟩

theorem torusUnipotent_val (t : A) (u : N) :
    (torusUnipotent t u : G) = logTorus t * (u : G) := rfl

theorem torusUnipotent_mul (s t : A) (v u : N) :
    torusUnipotent s v * torusUnipotent t u = torusUnipotent (s+t) (conjTorus (-t) v * u) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, torusUnipotent_val, conjTorus_val, logTorus_neg, logTorus_add]
  group

theorem torusUnipotent_as_nak (t : A) (u : N) :
    (torusUnipotent t u : G) = (conjTorus t u : G) * logTorus t * ((1 : K) : G) := by
  rw [torusUnipotent_val, conjTorus_val, Subgroup.coe_one, mul_one, inv_mul_cancel_right]

/-- Ordered diagonal and unipotent coordinates for the positive Borel subgroup. -/
def torusUnipotentHomeomorph (k : ℕ) :
    ((Fin k → ℝ) × Langlands.GeneralLinear.upperUnipotent k ℂ) ≃ₜ positiveBorel k where
  toFun p := torusUnipotent p.1 p.2
  invFun b := (alpha b.val, conjTorus (-(alpha b.val)) (npart b.val))
  left_inv := by
    rintro ⟨t,u⟩
    change (alpha (torusUnipotent t u : Langlands.GeneralLinear k ℂ),
      conjTorus (-alpha _) (npart _)) = _
    rw [torusUnipotent_as_nak, alpha_iwasawa, npart_iwasawa, conjTorus_neg]
  right_inv := by
    intro b
    apply Subtype.ext
    change (torusUnipotent (alpha b.val) (conjTorus (-alpha b.val) (npart b.val)) :
      Langlands.GeneralLinear k ℂ) = b.val
    rw [torusUnipotent_val, conjTorus_val, logTorus_neg, inv_inv, ← mul_assoc,
      ← mul_assoc,
      mul_inv_cancel, one_mul]
    simpa only [mem_positiveBorel_iff.mp b.property, Subgroup.coe_one, mul_one] using
      npart_mul_logTorus_mul_kpart b.val
  continuous_toFun := ((continuous_logTorus.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    apply Continuous.prodMk (continuous_alpha.comp continuous_subtype_val)
    apply continuous_induced_rng.mpr
    change Continuous (fun b : positiveBorel k =>
      (conjTorus (-alpha b.val) (npart b.val) : Langlands.GeneralLinear k ℂ))
    simp only [conjTorus_val]
    have ha := continuous_alpha.comp (continuous_subtype_val (p := (· ∈ positiveBorel k)))
    have hu := continuous_subtype_val.comp (continuous_npart.comp
      (continuous_subtype_val (p := (· ∈ positiveBorel k))))
    exact ((continuous_logTorus.comp ha.neg).mul hu).mul (continuous_logTorus.comp ha.neg).inv

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable [MeasurableSpace (Langlands.GeneralLinear k ℂ)] [BorelSpace (Langlands.GeneralLinear k ℂ)]

private instance : SecondCountableTopology N :=
  (upperEntryCoordinates k («K» := ℂ)).secondCountableTopology

private instance : SecondCountableTopology B :=
  (torusUnipotentHomeomorph k).symm.secondCountableTopology

private theorem haar_borelProjection (μ : Measure G) [IsHaarMeasure μ] :
    (μ.map borelProjection).IsHaarMeasure := by
  have hm : Measurable (borelProjection (k := k)) := continuous_borelProjection.measurable
  have hs : Function.Surjective (borelProjection (k := k)) := fun b =>
    ⟨(b : G), borelProjection_coe b⟩
  have : IsOpenPosMeasure (μ.map borelProjection) :=
    continuous_borelProjection.isOpenPosMeasure_map hs
  have : IsFiniteMeasureOnCompacts (μ.map borelProjection) := by
    constructor
    intro s h
    rw [Measure.map_apply hm h.measurableSet]
    exact (isCompact_preimage_borelProjection h).measure_lt_top
  refine { map_mul_left_eq_self := fun b => ?_ }
  have he : (b * ·) ∘ borelProjection = borelProjection ∘ ((b : G) * ·) :=
    funext fun g => (borelProjection_mul b g).symm
  rw [Measure.map_map (measurable_const_mul b) hm, he,
    ← Measure.map_map hm (measurable_const_mul _), map_mul_left_eq_self]

private theorem haar_torusUnipotent (ν : Measure N) [IsHaarMeasure ν] [SigmaFinite ν] :
    ((volume.prod ν).map (torusUnipotentHomeomorph k)).IsHaarMeasure := by
  let e := torusUnipotentHomeomorph k
  have : IsOpenPosMeasure ((volume.prod ν).map e) :=
    e.continuous.isOpenPosMeasure_map e.surjective
  have : IsFiniteMeasureOnCompacts ((volume.prod ν).map e) :=
    IsFiniteMeasureOnCompacts.map _ e
  refine { map_mul_left_eq_self := fun b => ?_ }
  obtain ⟨⟨s,v⟩,rfl⟩ := e.surjective b
  let ψ := fun t : A => fun u : N => conjTorus (-t) v * u
  have hm : Measurable (Function.uncurry ψ) := by
    apply Continuous.measurable
    apply Continuous.mul _ continuous_snd
    apply continuous_induced_rng.mpr
    change Continuous (fun p : (A) × N => (conjTorus (-p.1) v : G))
    simp only [conjTorus_val]
    exact ((continuous_logTorus.comp continuous_fst.neg).mul continuous_const).mul
      (continuous_logTorus.comp continuous_fst.neg).inv
  have hp : MeasurePreserving (fun p : (A) × N => (s+p.1, ψ p.1 p.2))
      (volume.prod ν) (volume.prod ν) :=
    (measurePreserving_add_left volume s).skew_product hm
      (Filter.Eventually.of_forall fun t => map_mul_left_eq_self ν (conjTorus (-t) v))
  have he : (e (s,v) * ·) ∘ e = e ∘ (fun p : (A) × N => (s+p.1, ψ p.1 p.2)) :=
    funext fun p => torusUnipotent_mul s p.1 v p.2
  rw [Measure.map_map (measurable_const_mul _) e.measurable, he,
    ← Measure.map_map e.measurable hp.measurable, hp.map_eq]

/-- Integration of continuous right-unitary-invariant functions in diagonal-first
coordinates. The positive scalar depends only on the chosen Haar measures. -/
theorem exists_integral_torusUnipotent (μ : Measure G) [IsHaarMeasure μ]
    (ν : Measure N) [IsHaarMeasure ν] [SigmaFinite ν] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ F : G → ℂ, Continuous F →
      (∀ g : G, ∀ u : K, F (g * u.val) = F g) →
      (∫ g, F g ∂μ) = (c : ℂ) *
        ∫ p : (A) × N, F (logTorus p.1 * p.2.val) ∂volume.prod ν := by
  let e := torusUnipotentHomeomorph k
  let μ' := μ.map borelProjection
  let ν' := (volume.prod ν).map e
  let : IsHaarMeasure μ' := haar_borelProjection μ
  let : IsHaarMeasure ν' := haar_torusUnipotent ν
  let : LocallyCompactSpace N :=
    (upperEntryCoordinates k («K» := ℂ)).isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace B := e.symm.isClosedEmbedding.locallyCompactSpace
  let c := haarScalarFactor μ' ν'
  have he : μ' = c • ν' := isMulLeftInvariant_eq_smul μ' ν'
  refine ⟨c, haarScalarFactor_pos_of_isHaarMeasure μ' ν', ?_⟩
  intro F hF hu
  let f := fun b : B => F b.val
  have hf : Continuous f := hF.comp continuous_subtype_val
  have h₁ : (∫ g, F g ∂μ) = ∫ b, f b ∂μ' := by
    rw [integral_map continuous_borelProjection.measurable.aemeasurable
      hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with g
    exact (congrArg F (borelProjection_mul_kpart g)).symm.trans (hu _ _)
  rw [h₁, he, integral_smul_nnreal_measure, integral_map e.measurable.aemeasurable
    hf.aestronglyMeasurable, NNReal.smul_def, Complex.real_smul]
  rfl

end Langlands.KazhdanPatterson.KPArchRadial
