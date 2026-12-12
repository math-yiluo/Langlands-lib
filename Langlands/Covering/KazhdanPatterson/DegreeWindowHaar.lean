import Langlands.BaseChange.CentralQuotientWindowMeasure

/-! # Quotient Haar measure from a degree window -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set BaseChange
open scoped ENNReal Pointwise

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (o : E →* Multiplicative ℤ) (m : ℕ)

/-- A compact degree kernel makes each finite degree window compact. -/
theorem isCompact_degreeWindow_of_ker (hker : IsCompact (o.ker : Set E)) :
    IsCompact (degreeWindow o m 0) := by
  have h : degreeWindow o m 0 =
      ⋃ i ∈ Ico (0 : ℤ) (0 + m), {x | o x = Multiplicative.ofAdd i} := by
    ext x
    simp [degreeWindow]
    constructor
    · exact fun h => ⟨(o x).toAdd, h, rfl⟩
    · rintro ⟨i, hi, he⟩
      rw [he]
      exact hi
  rw [h]
  refine (finite_Ico _ _).isCompact_biUnion fun i _ => ?_
  rcases ({x | o x = Multiplicative.ofAdd i} : Set E).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]; exact isCompact_empty
  change o x = Multiplicative.ofAdd i at hx
  have h' : {y | o y = Multiplicative.ofAdd i} = (fun y => x * y) '' (o.ker : Set E) := by
    ext y
    constructor
    · intro hy
      refine ⟨x⁻¹ * y, MonoidHom.mem_ker.mpr ?_, mul_inv_cancel_left _ _⟩
      rw [map_mul, map_inv, hx, show o y = _ from hy, inv_mul_cancel]
    · rintro ⟨t, ht, rfl⟩
      change o (x * t) = _
      rw [map_mul, MonoidHom.mem_ker.mp ht, mul_one, hx]
  rw [h']
  exact hker.image (continuous_const.mul continuous_id)

variable (Z : Subgroup E) [Z.Normal] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (E ⧸ Z)] [BorelSpace (E ⧸ Z)] (μ : Measure E)

/-- Push the measure on the degree interval `[0,m)` down to the quotient by `Z`. -/
def degreeWindowQuotientMeasure : Measure (E ⧸ Z) :=
  (μ.restrict (degreeWindow o m 0)).map QuotientGroup.mk

omit [IsTopologicalGroup E] [Z.Normal] in
theorem degreeWindowQuotientMeasure_apply {A : Set (E ⧸ Z)} (hA : MeasurableSet A) :
    degreeWindowQuotientMeasure o m Z μ A = μ (QuotientGroup.mk ⁻¹' A ∩ degreeWindow o m 0) := by
  rw [degreeWindowQuotientMeasure, Measure.map_apply QuotientGroup.continuous_mk.measurable hA,
    Measure.restrict_apply (QuotientGroup.continuous_mk.measurable hA)]

variable {m : ℕ} (ho : Continuous fun x => (o x).toAdd) (hm : 0 < m)
  {z : Z} (hz : (o z.val).toAdd = m)

include ho hm hz in
theorem degreeWindowQuotientMeasure_isMulLeftInvariant [μ.IsMulLeftInvariant] :
    (degreeWindowQuotientMeasure o m Z μ).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).mp fun q A hA => ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
  have hA' : MeasurableSet ((fun h => (QuotientGroup.mk g : E ⧸ Z) * h) ⁻¹' A) :=
    measurable_const_mul _ hA
  rw [degreeWindowQuotientMeasure_apply o m Z μ hA', degreeWindowQuotientMeasure_apply o m Z μ hA]
  have hP : MeasurableSet (QuotientGroup.mk ⁻¹' A : Set E) :=
    QuotientGroup.continuous_mk.measurable hA
  have hD : degreeWindow o m 0 = (fun h => g * h) ⁻¹' degreeWindow o m (o g).toAdd := by
    rw [degreeWindow_mul_left, sub_self]
  change μ ((fun h => g * h) ⁻¹' (QuotientGroup.mk ⁻¹' A) ∩ degreeWindow o m 0) = _
  conv_lhs => rw [hD, ← Set.preimage_inter, measure_preimage_mul]
  refine measure_inter_degreeWindow_eq o ho.measurable hm hz μ hP ?_ _ _
  intro k h
  have hz' : (QuotientGroup.mk (z.val ^ k) : E ⧸ Z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Z.zpow_mem z.property k)
  simp only [Set.mem_preimage, QuotientGroup.mk_mul, hz', one_mul]

include ho hm hz in
/-- A period in `Z` and compactness of the degree-zero part of `Z` suffice to
obtain a Haar measure on the quotient. -/
theorem degreeWindowQuotientMeasure_isHaarMeasure [T2Space E] [LocallyCompactSpace E]
    [T2Space (E ⧸ Z)] [μ.IsHaarMeasure]
    (hker : IsCompact ((o.comp Z.subtype).ker : Set Z)) :
    (degreeWindowQuotientMeasure o m Z μ).IsHaarMeasure := by
  have := degreeWindowQuotientMeasure_isMulLeftInvariant o Z μ ho hm hz
  have hopen : IsOpen {g : E | (o g).toAdd = 0} :=
    (isOpen_discrete ({0} : Set ℤ)).preimage ho
  obtain ⟨K, hK, h1, hK0⟩ := exists_compact_subset hopen (show (1 : E) ∈ _ by simp)
  let q : E → E ⧸ Z := QuotientGroup.mk
  have hq : IsCompact (q '' K) := hK.image QuotientGroup.continuous_mk
  have hi : (interior (q '' K)).Nonempty := by
    refine ⟨q 1, mem_interior.mpr ⟨q '' interior K, image_mono interior_subset,
      QuotientGroup.isOpenMap_coe _ isOpen_interior, ⟨1, h1, rfl⟩⟩⟩
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ (q '' K) hq hi ?_ ?_
  · rw [degreeWindowQuotientMeasure_apply o m Z μ hq.measurableSet]
    refine (lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨1, h1⟩) (measure_mono ?_)).ne'
    intro g hg
    have hg' := interior_subset hg
    refine ⟨⟨g, hg', rfl⟩, ?_⟩
    have he : (o g).toAdd = 0 := hK0 hg'
    simp [degreeWindow, he, hm]
  · rw [degreeWindowQuotientMeasure_apply o m Z μ hq.measurableSet]
    have hC := (isCompact_degreeWindow_of_ker (o.comp Z.subtype) m hker).image
      (continuous_subtype_val (p := fun g => g ∈ Z))
    refine ne_top_of_le_ne_top (hK.mul hC).measure_lt_top.ne (measure_mono ?_)
    rintro g ⟨⟨k, hk, hkg⟩, hg⟩
    let t : Z := ⟨k⁻¹ * g, QuotientGroup.eq.mp hkg⟩
    refine ⟨k, hk, t.val, ⟨t, ?_, rfl⟩, mul_inv_cancel_left _ _⟩
    have he : (o k).toAdd = 0 := hK0 hk
    simpa [degreeWindow, t, he] using hg

end Langlands.QuotientIntegration
