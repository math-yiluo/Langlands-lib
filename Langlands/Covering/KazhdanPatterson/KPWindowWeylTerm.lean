import Langlands.Covering.KazhdanPatterson.DegreeWindowOrbital
import Langlands.Covering.KazhdanPatterson.KPDeterminantWindow

/-! # A single elliptic Weyl term on a cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Set BaseChange QuotientIntegration TraceFormula _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical ENNReal

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (J : Subgroup σ.Extension)

local notation "E" => σ.Extension
local notation "Z" => Subgroup.center E
local notation "Q" => E ⧸ Z
local notation "QJ" => J ⧸ Subgroup.subgroupOf Z J
local notation "C" t:max => twistedCentralizer (MonoidHom.id E) t
local notation "W" => kpDeterminantWindow σ

/-- The window measure on the actual central quotient of the cover. -/
def kpWindowCentralMeasure [MeasurableSpace E] [MeasurableSpace Q] (μ : Measure E) :
    Measure Q := (μ.restrict W).map QuotientGroup.mk

/-- For a good torus element, the centralizer measure in Weyl integration agrees
with the torus measure after both are pushed forward to the cover. This identifies
the scalar relating the orbital integral to the central conjugation average. -/
theorem kpWindowCentralMeasure_integral_conj (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    letI : MeasurableSpace Q := borel Q
    ∀ (μ : Measure E) [μ.IsHaarMeasure] [(kpWindowCentralMeasure σ μ).IsInvInvariant]
      (μJ : Measure J) (t : J) (η : Measure (C t.val)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (C t.val))),
      Measure.map Subtype.val η = Measure.map Subtype.val μJ →
      IsCompatible (C t.val) μ η ν → ∀ f : E → ℂ, Measurable f →
      ∫ q, f (centralConj t.val q) ∂kpWindowCentralMeasure σ μ =
        ((μJ {j | j.val ∈ W}).toReal : ℂ) * orbitalIntegral t.val ν f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro μ _ hinv μJ t η _ _ ν he hν f hf
  have : (degreeWindowQuotientMeasure (kpDeterminantOrder σ) (r * n) Z μ).IsInvInvariant := hinv
  have hW := (isClopen_kpDeterminantWindow σ D).isOpen.measurableSet
  have hvol : degreeWindowVolume (kpDeterminantOrder σ) (r * n) (C t.val) η =
      μJ {j | j.val ∈ W} := by
    have h := congrArg (fun ρ : Measure E => ρ W) he
    rw [Measure.map_apply measurable_subtype_coe hW, Measure.map_apply measurable_subtype_coe hW] at h
    exact h
  obtain ⟨z, hz⟩ := exists_kpCentralDeterminantOrder_uniformizer σ
  rw [← hvol]
  exact hν.integral_centralConj_degreeWindow t.val (kpDeterminantOrder σ)
    (continuous_kpDeterminantOrder_toAdd σ D) (Nat.mul_pos hr (NeZero.pos n)) (z := z) hz hf

/-- A class function and a window cutoff can be taken outside the orbital integral. -/
theorem orbitalIntegral_kpWindow_mul (t : E) [MeasurableSpace (LeftQuotient (C t))]
    (ν : Measure (LeftQuotient (C t))) (χ f : E → ℂ)
    (hχ : ∀ x g, χ (x⁻¹ * g * x) = χ g) :
    orbitalIntegral t ν (fun g => χ g * (W).indicator f g) =
      (W).indicator (fun x => χ x * orbitalIntegral t ν f) t := by
  have he : twistedOrbitFunction (MonoidHom.id E) t (fun g => χ g * (W).indicator f g) =
      fun q => (W).indicator (fun x => χ x * twistedOrbitFunction (MonoidHom.id E) t f q) t := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
    simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, hχ]
    by_cases ht : t ∈ W <;> simp [indicator, kpDeterminantWindow_conj_iff, ht]
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [he]
  by_cases ht : t ∈ W <;> simp [ht, integral_const_mul]

/-- A Weyl term for a closed subgroup compact modulo the ambient center. The
condition on `p` only concerns the conjugation averages at contributing elements. -/
theorem integral_kpWindowWeylTerm (hr : 0 < r) (hn : (n : F) ≠ 0) (hle : Z ≤ J) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    letI : MeasurableSpace Q := borel Q
    letI : MeasurableSpace QJ := borel QJ
    IsClosed (J : Set E) → CompactSpace QJ →
    ∀ (μ : Measure E) [μ.IsHaarMeasure] [(kpWindowCentralMeasure σ μ).IsInvInvariant]
      (μJ : Measure J) [μJ.IsHaarMeasure] (νJ : Measure QJ) [νJ.IsHaarMeasure]
      (η : ∀ t : J, Measure (C t.val)) (ν : ∀ t : J, Measure (LeftQuotient (C t.val)))
      (good : J → Prop) (w : J → ℂ) (χ f : E → ℂ) (p : QJ → ℂ),
      (∀ t, good t → ∃ (_ : (η t).IsHaarMeasure) (_ : (η t).IsMulRightInvariant),
        Measure.map Subtype.val (η t) = Measure.map Subtype.val μJ ∧
          IsCompatible (C t.val) μ (η t) (ν t)) →
      (∀ x g, χ (x⁻¹ * g * x) = χ g) → Measurable f → Measurable p →
      (∀ t : J, p (QuotientGroup.mk t) = if good t then
          w t * χ t.val * ∫ q, f (centralConj t.val q) ∂kpWindowCentralMeasure σ μ else 0) →
      (∫ t : J, if good t then
          w t * orbitalIntegral t.val (ν t) (fun g => χ g * (W).indicator f g) else 0 ∂μJ) =
        ((νJ univ).toReal : ℂ)⁻¹ * ∫ q, p q ∂νJ := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  let : MeasurableSpace QJ := borel QJ
  have : BorelSpace QJ := ⟨rfl⟩
  intro hJ hQ μ _ hinv μJ _ νJ _ η ν good w χ f p hν hχ hf hp hpval
  let U := {j : J | j.val ∈ W}
  have hU : MeasurableSet U := ((isClopen_kpDeterminantWindow σ D).isOpen.preimage
    continuous_subtype_val).measurableSet
  let q : J → QJ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  have hH := isHaarMeasure_map_subgroup_kpDeterminantWindow σ D J hr hn hle hJ μJ
  have he : (μJ.restrict U).map q univ = μJ U := by
    rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have h0 : ((μJ U).toReal : ℂ) ≠ 0 := by
    rw [← he]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
      (isOpen_univ.measure_pos _ univ_nonempty).ne' isCompact_univ.measure_lt_top.ne).ne'
  rw [← normalized_integral_subgroup_kpDeterminantWindow σ D J hr hn hle hJ hQ μJ νJ p hp,
    ← integral_indicator hU, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t.val ∈ W
  · rw [indicator_of_mem (show t ∈ U from ht), hpval]
    by_cases hg : good t
    · obtain ⟨hη, hrη, heq, hc⟩ := hν t hg
      rw [ite_eq_left hg, ite_eq_left hg, orbitalIntegral_kpWindow_mul σ t.val (ν t) χ f hχ,
        indicator_of_mem ht, kpWindowCentralMeasure_integral_conj σ D J hr hn μ μJ t
          (η t) (ν t) heq hc f hf]
      change _ = ((μJ U).toReal : ℂ)⁻¹ * (_ * (((μJ U).toReal : ℂ) * _))
      rw [mul_left_comm (w t * χ t.val), inv_mul_cancel_left₀ h0, mul_assoc]
    · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]
  · rw [indicator_of_notMem (show t ∉ U from ht), mul_zero]
    split
    · rw [orbitalIntegral_kpWindow_mul σ t.val (ν t) χ f hχ, indicator_of_notMem ht, mul_zero]
    · rfl

end Langlands.KazhdanPatterson
