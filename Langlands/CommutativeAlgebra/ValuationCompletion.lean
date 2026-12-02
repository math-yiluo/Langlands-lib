import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Integers under a dense embedding of discretely valued fields -/

noncomputable section

open Filter Topology ValuativeRel IsLocalRing

namespace Langlands.CommutativeAlgebra.ValuationCompletion

section Center

variable {A K F Γ : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- A valuation on a field embedding pulls back to the valuation ring `A` if it is centred
at the maximal ideal of `A`. -/
theorem integers_of_center (i : K →+* F) (v : Valuation F Γ)
    (h : ∀ a : A, v (i (algebraMap A K a)) ≤ 1 ∧
      (v (i (algebraMap A K a)) < 1 ↔ a ∈ maximalIdeal A)) :
    (v.comap i).Integers A := by
  refine ⟨IsFractionRing.injective A K, fun a => (h a).1, ?_⟩
  intro x hx
  rcases le_or_gt (ValuationRing.valuation A K x) 1 with hxA | hxA
  · exact (ValuationRing.integers A K).exists_of_le_one hxA
  have hxiA : ValuationRing.valuation A K x⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans hxA)]
    exact hxA
  obtain ⟨a, ha⟩ := (ValuationRing.integers A K).exists_of_le_one hxiA.le
  have hnonunit : a ∈ maximalIdeal A := by
    change ¬ IsUnit a
    intro hu
    rw [← ha, (ValuationRing.integers A K).isUnit_iff_valuation_eq_one.mp hu] at hxiA
    exact lt_irrefl _ hxiA
  have hva := (h a).2.mpr hnonunit
  rw [ha, map_inv₀, map_inv₀] at hva
  have hvx : 0 < v (i x) := zero_lt_iff.mpr fun hzero => by
    have hz : x = 0 := (map_eq_zero_iff i i.injective).mp (v.zero_iff.mp hzero)
    simp [hz] at hxA
  exact ((inv_lt_one₀ hvx).mp hva).not_ge hx |>.elim

end Center

section Dense

variable {A K F : Type*} [CommRing A] [Field K] [Algebra A K] [Field F] [ValuativeRel F]
  (i : K →+* F) (h : ((valuation F).comap i).Integers A)

/-- Restrict a valued embedding of fraction fields to their integer rings. -/
def integersMap : A →+* (valuation F).integer :=
  (i.comp (algebraMap A K)).codRestrict (valuation F).integer h.map_le_one

@[simp]
theorem integersMap_coe (a : A) : (integersMap i h a : F) = i (algebraMap A K a) := rfl

/-- Divisibility between source integers is preserved and reflected. -/
theorem integersMap_dvd_iff {a b : A} : integersMap i h a ∣ integersMap i h b ↔ a ∣ b :=
  (Valuation.integer.integers (valuation F)).dvd_iff_le.trans h.dvd_iff_le.symm

/-- The extension of an ideal to the target integer ring contracts back to the original ideal. -/
theorem comap_map_integersMap [IsPrincipalIdealRing A] (I : Ideal A) :
    (I.map (integersMap i h)).comap (integersMap i h) = I := by
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  ext b
  simp only [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    integersMap_dvd_iff]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem exists_close_integer (hi : DenseRange i) (x : (valuation F).integer)
    {γ : ValueGroupWithZero F}
    (hγ : γ ≠ 0) (hγ1 : γ ≤ 1) : ∃ a : A, valuation F (integersMap i h a - x : F) < γ := by
  have hN : {z : F | valuation F (z - x) < γ} ∈ 𝓝 (x : F) := by
    have ht : Tendsto (fun z : F => z - x) (𝓝 (x : F)) (𝓝 0) := by
      simpa using (continuous_sub_right (x : F)).tendsto (x : F)
    exact ht ((IsValuativeTopology.hasBasis_nhds_zero' F).mem_of_mem hγ)
  obtain ⟨_, hb, b, rfl⟩ := mem_closure_iff_nhds.mp (hi (x : F)) _ hN
  have hb' : valuation F (i b - x) < γ := hb
  have hb1 : valuation F (i b) ≤ 1 := calc
    valuation F (i b) = valuation F (i b - x + x) := by rw [sub_add_cancel]
    _ ≤ max (valuation F (i b - x)) (valuation F x) := (valuation F).map_add _ _
    _ ≤ 1 := max_le (hb'.le.trans hγ1) x.property
  obtain ⟨a, rfl⟩ := h.exists_of_le_one hb1
  exact ⟨a, hb'⟩

/-- A dense embedding extends the source maximal ideal to the target maximal ideal. -/
theorem map_maximalIdeal [IsLocalRing A] (hi : DenseRange i) :
    (maximalIdeal A).map (integersMap i h) = maximalIdeal (valuation F).integer := by
  let V := (valuation F).integer
  let v := valuation F
  have hmem (a : A) : integersMap i h a ∈ maximalIdeal V ↔ a ∈ maximalIdeal A := by
    change ¬ IsUnit (integersMap i h a) ↔ ¬ IsUnit a
    exact not_congr ((Valuation.integer.integers v).isUnit_iff_valuation_eq_one.trans
      h.isUnit_iff_valuation_eq_one.symm)
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun a ha => (hmem a).mpr ha
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.span_singleton_le_iff_mem]
    have hp := Valuation.integer.integers v
    obtain ⟨a, ha⟩ := exists_close_integer i h hi π
      (hp.valuation_irreducible_pos hπ).ne' (hp.valuation_irreducible_lt_one hπ).le
    have he := v.map_eq_of_sub_lt ha
    have haM : a ∈ maximalIdeal A := (hmem a).mp (by
      change ¬ IsUnit (integersMap i h a)
      rw [hp.isUnit_iff_valuation_eq_one]
      exact he.trans_lt (hp.valuation_irreducible_lt_one hπ) |>.ne)
    have hdvd : integersMap i h a ∣ π := hp.dvd_iff_le.mpr he.ge
    obtain ⟨r, hr⟩ := hdvd
    rw [hr]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ haM)

/-- Reduction of a dense integer map is surjective modulo each extended nonzero ideal. -/
theorem surjective_quotient_integersMap [IsPrincipalIdealRing A] (hi : DenseRange i)
    (I : Ideal A) (hI : I ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk (I.map (integersMap i h))).comp (integersMap i h)) := by
  let V := (valuation F).integer
  let f := integersMap i h
  let v := valuation F
  obtain ⟨t, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have ht_ne : t ≠ 0 := fun ht => hI (Ideal.span_singleton_eq_bot.mpr ht)
  have ht0 : f t ≠ 0 := by
    intro ht
    apply ht_ne
    have hval := congrArg Subtype.val ht
    exact h.hom_inj (i.injective (by
      simpa only [f, integersMap_coe, Subring.coe_zero, map_zero] using hval))
  have hv := Valuation.integer.integers v
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := exists_close_integer i h hi x (hv.valuation_pos_iff_ne_zero.mpr ht0).ne'
    (hv.map_le_one (f t))
  refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact hv.dvd_iff_le.mpr ha.le

end Dense

end Langlands.CommutativeAlgebra.ValuationCompletion
