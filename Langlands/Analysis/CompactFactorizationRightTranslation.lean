import Langlands.Analysis.Local.CompactFactorizationHaar
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Right translation of modular functions in compact coordinates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.CompactFactorization

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {P K : Subgroup G} [LocallyCompactSpace P]

/-- In exact product coordinates `P K`, normalized or unnormalized integration over `K`
is right invariant on functions which transform by the modular character on the left. -/
def CompactFactorizationRightTranslationStatement
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {P K : Subgroup G} [LocallyCompactSpace P] : Prop :=
  ∀ (e : P × K ≃ₜ G), (∀ z, e z = (z.1 : G) * (z.2 : G)) →
    IsClosed (P : Set G) → IsCompact (K : Set G) →
    ∀ (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
      (ν : Measure K) [IsHaarMeasure ν] (φ : G → ℝ≥0∞), Measurable φ →
    (∀ (p : P) (y : G), φ ((p : G) * y) = (modularCharacter p : ℝ≥0∞) * φ y) →
    ∀ g : G, (∫⁻ k : K, φ ((k : G) * g) ∂ν) = ∫⁻ k : K, φ (k : G) ∂ν

theorem lintegral_compact_mul_right_of_modular :
    CompactFactorizationRightTranslationStatement (P := P) (K := K) := by
  intro e he hP hK μ _ _ ν _ φ hφ hcov g
  let : SecondCountableTopology P :=
    TopologicalSpace.Subtype.secondCountableTopology (P : Set G)
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μP : Measure P := haar
  have hPK (y : G) : ∃ p ∈ P, ∃ k ∈ K, y = p * k := by
    obtain ⟨⟨p, k⟩, rfl⟩ := e.surjective y
    exact ⟨p, p.property, k, k.property, he (p, k)⟩
  obtain ⟨c, hc, hμ⟩ := exists_pos_eq_smul_map_mul_prod μ P hP K hK hPK μP ν
  rw [← funext he] at hμ
  have hsplit (f : G → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ y, f y ∂μ = (c : ℝ≥0∞) * ∫⁻ k : K, ∫⁻ p : P, f (e (p, k)) ∂μP ∂ν := by
    have hfe : Measurable (fun z : P × K => f (e z)) := hf.comp e.continuous.measurable
    rw [hμ, lintegral_smul_measure, lintegral_map hf e.continuous.measurable,
      lintegral_prod_symm' _ hfe, ENNReal.smul_def, smul_eq_mul]
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (1 : P)
  have hWm := hWc.isClosed.measurableSet
  have hWpos : μP W ≠ 0 := (measure_pos_of_mem_nhds μP hW).ne'
  have hWfin : μP W ≠ ∞ := hWc.measure_lt_top.ne
  let χ : P → ℝ≥0∞ := W.indicator 1
  have hχ : Measurable χ := measurable_one.indicator hWm
  have hχ_int : ∫⁻ p, χ p ∂μP = μP W := lintegral_indicator_one hWm
  let f : G → ℝ≥0∞ := fun y => χ (e.symm y).1 * φ ((e.symm y).2 : G)
  have hf : Measurable f :=
    (hχ.comp (continuous_fst.comp e.symm.continuous).measurable).mul
      (hφ.comp (continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)).measurable)
  have hf_pair (p : P) (k : K) : f (e (p, k)) = χ p * φ (k : G) := by simp [f]
  have hslice (y : G) : ∫⁻ p : P, f ((p : G) * y) ∂μP = μP W * φ y := by
    obtain ⟨⟨q, k⟩, rfl⟩ := e.surjective y
    have hfactor (p : P) : (p : G) * e (q, k) = e (p * q, k) := by
      rw [he, he]
      exact (mul_assoc _ _ _).symm
    simp_rw [hfactor, hf_pair]
    have hχq : Measurable (fun p : P => χ (p * q)) := hχ.comp (measurable_mul_const q)
    rw [lintegral_mul_const _ hχq,
      ← lintegral_map hχ (measurable_mul_const q),
      map_right_mul_eq_modularCharacterFun_smul μP q, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul, hχ_int, he, hcov]
    change ((modularCharacter q : ℝ≥0∞) * μP W) * φ (k : G) =
      μP W * ((modularCharacter q : ℝ≥0∞) * φ (k : G))
    ac_rfl
  have htranslate : ∫⁻ y, f (y * g) ∂μ = ∫⁻ y, f y ∂μ := by
    rw [← lintegral_map hf (measurable_mul_const g), map_mul_right_eq_self]
  have ht := hsplit (fun y => f (y * g)) (hf.comp (measurable_mul_const g))
  have h := hsplit f hf
  simp_rw [he, mul_assoc, hslice, lintegral_const_mul' _ _ hWfin] at ht
  simp_rw [he, hslice, lintegral_const_mul' _ _ hWfin] at h
  have hkey := ht.symm.trans (htranslate.trans h)
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  apply (ENNReal.mul_left_inj hWpos hWfin).mp
  apply (ENNReal.mul_left_inj hc' ENNReal.coe_ne_top).mp
  simpa only [mul_comm (μP W), mul_comm (c : ℝ≥0∞)] using hkey

end Langlands.CompactFactorization
