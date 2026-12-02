import Langlands.Representation.Conductor.UnramifiedPrincipalSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Unramified normalization to a finite-order central character -/

noncomputable section

namespace Langlands.JacquetLanglands

open GeneralLinear.Iwasawa Conductor.UnramifiedPrincipalSeries

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem isCompact_ker_ordHom {ϖ : Fˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    IsCompact ((ordHom hϖ).ker : Set Fˣ) := by
  let S : Set F := {x | ValuativeRel.valuation F x = 1}
  have hS : IsCompact S := by
    have hclosed : IsClosed S := by
      simpa only [Valuation.restrict_eq_one_iff] using
        (ValuativeRel.valuation F).isClosed_sphere (r := 1)
    exact (IsNonarchimedeanLocalField.isCompact_closedBall F 1).of_isClosed_subset
      hclosed fun x hx => le_of_eq hx
  have heq : ((ordHom hϖ).ker : Set Fˣ) = Units.val ⁻¹' S := by
    ext a
    exact ord_eq_zero_iff hϖ a
  rw [heq]
  refine Units.isEmbedding_val₀.isInducing.isCompact_preimage' hS fun x hx => ?_
  have hx₀ : x ≠ 0 := by
    rintro rfl
    have h : ValuativeRel.valuation F 0 = 1 := hx
    rw [map_zero] at h
    exact zero_ne_one h
  exact ⟨Units.mk0 x hx₀, rfl⟩

private theorem finite_order_of_eq_one_uniformizer {ϖ : Fˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (η : Fˣ →* ℂˣ) (hη : IsOpen (η.ker : Set Fˣ)) (hηϖ : η ϖ = 1) :
    ∃ m : ℕ, 0 < m ∧ η ^ m = 1 := by
  let K : Subgroup Fˣ := (ordHom hϖ).ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_ker_ordHom hϖ)
  let U : Subgroup K := η.ker.subgroupOf K
  have hU : IsOpen (U : Set K) := Subgroup.subgroupOf_isOpen K η.ker hη
  let : Finite (K ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  refine ⟨U.index, Nat.pos_of_ne_zero U.index_ne_zero_of_finite, ?_⟩
  apply MonoidHom.ext
  intro a
  let b : Fˣ := a * ϖ ^ (-ord hϖ a)
  have hb : b ∈ K := by
    change ord hϖ b = 0
    simp only [b, ord_mul, ord_zpow, ord_uniformizer, mul_one, add_neg_cancel]
  have hab : η b = η a := by simp [b, hηϖ]
  have hpow := Subgroup.mem_subgroupOf.mp (U.pow_index_mem ⟨b, hb⟩)
  rw [Subgroup.coe_pow, MonoidHom.mem_ker, map_pow, hab] at hpow
  change η a ^ U.index = 1
  exact hpow

/-- A smooth character becomes finite-order after multiplication by the `n`-th
power of a smooth unramified character. The latter is unitary if the former is. -/
theorem exists_unramified_normalization_to_finite_order
    (ω : Fˣ →* ℂˣ) (hω : IsOpen (ω.ker : Set Fˣ))
    {n : ℕ} (hn : 0 < n) :
    ∃ χ : Fˣ →* ℂˣ, IsOpen (χ.ker : Set Fˣ) ∧
      (∀ a : Fˣ, ValuativeRel.valuation F (a : F) = 1 → χ a = 1) ∧
      IsOpen (((ω * χ ^ n).ker) : Set Fˣ) ∧
      (∃ m : ℕ, 0 < m ∧ (ω * χ ^ n) ^ m = 1) ∧
      ((∀ a, ‖(ω a : ℂ)‖ = 1) → ∀ a, ‖(χ a : ℂ)‖ = 1) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizingElement F
  let r : ℂ := ((ω ϖ)⁻¹ : ℂˣ).val ^ ((n : ℂ)⁻¹)
  have hr : r ^ n = ((ω ϖ)⁻¹ : ℂˣ).val := Complex.cpow_nat_inv_pow _ hn.ne'
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hr
    exact (Units.ne_zero ((ω ϖ)⁻¹)) hr.symm
  let z : ℂˣ := Units.mk0 r hr₀
  have hz : z ^ n = (ω ϖ)⁻¹ := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hr
  let χ := character hϖ z
  have hχ : IsOpen (χ.ker : Set Fˣ) := isOpen_ker_character hϖ z
  have hnew : IsOpen ((ω * χ ^ n).ker : Set Fˣ) := by
    apply Subgroup.isOpen_mono (H₁ := ω.ker ⊓ χ.ker) ?_ (hω.inter hχ)
    intro a ha
    change ω a * χ a ^ n = 1
    rw [MonoidHom.mem_ker.mp ha.1, MonoidHom.mem_ker.mp ha.2, one_pow, mul_one]
  refine ⟨χ, hχ, fun a ha => character_unit hϖ z ha, hnew, ?_, ?_⟩
  · apply finite_order_of_eq_one_uniformizer hϖ _ hnew
    change ω ϖ * character hϖ z ϖ ^ n = 1
    rw [character_uniformizer, hz, mul_inv_cancel]
  · intro hωunit a
    have hznorm : ‖(z : ℂ)‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hz, Units.val_inv_eq_inv_val, norm_inv, hωunit,
        inv_one]
    rw [character_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hznorm, one_zpow]

/-- A smooth unitary scalar character becomes finite-order after multiplication by the
`n`-th power of a smooth unitary unramified character, for every positive `n`. -/
theorem exists_unramified_mul_pow_finite_order
    (ω : Fˣ →* ℂˣ) (hω : IsOpen (ω.ker : Set Fˣ)) (hωunit : ∀ a, ‖(ω a : ℂ)‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ χ : Fˣ →* ℂˣ, IsOpen (χ.ker : Set Fˣ) ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      (∀ a : Fˣ, ValuativeRel.valuation F (a : F) = 1 → χ a = 1) ∧
      ∃ m : ℕ, 0 < m ∧ (ω * χ ^ n) ^ m = 1 := by
  obtain ⟨χ, hχ, hunr, _, hfin, hunit⟩ := exists_unramified_normalization_to_finite_order ω hω hn
  exact ⟨χ, hχ, hunit hωunit, hunr, hfin⟩

end Langlands.JacquetLanglands
