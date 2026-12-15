import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPRegularBlockStarProof
import Langlands.ClassFieldTheory.Local.GaloisNormOrder

/-! # A quadratic symbol and an even order unramified character -/

noncomputable section
namespace Langlands.KazhdanPatterson.EllipticStar

open ValuativeRel LocalClassField ClassFieldTheory.Local
open private RegularBlock.hilbertSymbol_algebraMap_right from
  Langlands.Covering.KazhdanPatterson.KPRegularBlockStarProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem eval_unramified {G : Type} [CommGroup G] (χ : Fˣ →* G)
    (hu : ∀ a : Fˣ, valuation F (a : F) = 1 → χ a = 1) (a : Fˣ) :
    χ a = χ (localUniformizer F) ^ normalizedUnitOrder F (.ofMul a) := by
  rw [← map_zpow, ← div_eq_one, ← map_div]
  apply hu
  rw [← normalizedUnitOrder_eq_zero_iff, ofMul_div, map_sub, ofMul_zpow, map_zsmul,
    normalizedUnitOrder_localUniformizer, zsmul_eq_mul, mul_one, Int.cast_id, sub_self]

private theorem order_unramified (χ : Fˣ →* ℂˣ)
    (hu : ∀ a : Fˣ, valuation F (a : F) = 1 → χ a = 1) :
    orderOf (χ (localUniformizer F)) = χ.ker.index := by
  rw [Subgroup.index_ker, ← Nat.card_zpowers]
  apply congrArg (fun H : Subgroup ℂˣ => Nat.card H)
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr ⟨_, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (eval_unramified χ hu a).symm⟩

variable [CharZero F]

private theorem hilbert_uniformizer (h₂ : valuation F (2 : F) = 1) {x : Fˣ}
    (hv : valuation F (x : F) = 1) (hx : ¬ IsSquare (x : F)) :
    hilbertSymbol F x (localUniformizer F) = -1 := by
  refine (Int.units_eq_one_or _).resolve_left fun h => ?_
  obtain ⟨y, hy⟩ := exists_hilbertSymbol_eq_neg_one hx
  rw [eval_unramified (hilbertSymbol F x) (fun _ => hilbertSymbol_eq_one_of_valuation_eq_one h₂ hv)
    y, h, one_zpow] at hy
  exact (by decide : (1 : ℤˣ) ≠ -1) hy

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharZero E] [Algebra F E] [FiniteDimensional F E] [ValuativeExtension F E] [IsGalois F E]

omit [CharZero F] [CharZero E] in
theorem norm_valuation_one (w : Eˣ) :
    valuation F (normUnits F E w : F) = 1 ↔ valuation E (w : E) = 1 := by
  rw [← normalizedUnitOrder_eq_zero_iff, ← normalizedUnitOrder_eq_zero_iff]
  have h := localRamificationFactor_mul_normalizedUnitOrder_norm (K := F) w
  have he : (localRamificationFactor F E : ℤ) ≠ 0 := by exact_mod_cast (localRamificationFactor_pos F E).ne'
  have hd : (Module.finrank F E : ℤ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'
  change (↑(localRamificationFactor F E) : ℤ) * normalizedUnitOrder F (.ofMul (normUnits F E w)) = _ at h
  rw [← mul_eq_zero_iff_left he, h, mul_eq_zero_iff_left hd]

/-- For a norm equal to a square, compute the corrected quadratic symbol on the
upper field by a character on the square root in the base field. -/
def NormCharacterSign (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [CharZero E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeExtension F E] [IsGalois F E] : Prop :=
  valuation F (2 : F) = 1 → ∀ m : ℕ, Module.finrank F E = 2 * m →
    ∀ χ : Fˣ →* ℂˣ, χ.ker.index = 2 * m → (∀ a : Fˣ, valuation F (a : F) = 1 → χ a = 1) →
    ∀ (t w : Eˣ) (R : Fˣ), normUnits F E w = R ^ 2 → χ (R ^ 2) = 1 →
      valuation E (t : E) = 1 → ¬ IsSquare ((normUnits F E t : F) * (-1) ^ m) →
      (((hilbertSymbol E t w * hilbertSymbol F (-1) R : ℤˣ) : ℤ) : ℂ) = (χ R : ℂ)

set_option maxHeartbeats 800000 in
theorem normCharacterSign : NormCharacterSign F E := by
  intro h₂ m hd χ hχ hu t w R hw hχR ht hns
  let π := localUniformizer F
  have hz : orderOf (χ π) = 2 * m := (order_unramified χ hu).trans hχ
  have hm : 0 < m := by have := Module.finrank_pos (R := F) (M := E); omega
  have hzneg : ((χ π ^ m : ℂˣ) : ℂ) = -1 := by
    have hsq : ((χ π ^ m : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m, ← hz, pow_orderOf_eq_one, Units.val_one]
    refine (sq_eq_one_iff.mp hsq).resolve_left fun h => ?_
    have hdiv := orderOf_dvd_of_pow_eq_one (show χ π ^ m = 1 from Units.ext h)
    rw [hz] at hdiv
    exact (Nat.not_dvd_of_pos_of_lt hm (by omega)) hdiv
  rw [eval_unramified χ hu, ofMul_pow, map_nsmul, nsmul_eq_mul, ← orderOf_dvd_iff_zpow_eq_one,
    show orderOf (χ (localUniformizer F)) = 2 * m from hz, Nat.cast_mul] at hχR
  obtain ⟨k, hk⟩ := hχR
  rw [mul_assoc] at hk
  have hr := mul_left_cancel₀ (show ((2 : ℕ) : ℤ) ≠ 0 by decide) hk
  let b := Units.map (algebraMap F E).toMonoidHom (π ^ k)
  have hb : normUnits F E b = (π ^ k) ^ Module.finrank F E :=
    Units.ext (Algebra.norm_algebraMap (S := E) (↑(π ^ k) : F))
  have hw' : valuation E (↑(w / b) : E) = 1 := by
    rw [← norm_valuation_one (F := F), ← normalizedUnitOrder_eq_zero_iff, map_div, hw, hb,
      ofMul_div, map_sub, ofMul_pow, ofMul_pow, ofMul_zpow, map_nsmul, map_nsmul, map_zsmul,
      normalizedUnitOrder_localUniformizer, hr, hd, nsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have h₂E : valuation E (2 : E) = 1 := by
    have h : valuation F (normUnits F E (Units.mk0 2 two_ne_zero) : F) = 1 := by
      change valuation F (Algebra.norm F (2 : E)) = 1
      rw [← map_ofNat (algebraMap F E) 2, Algebra.norm_algebraMap, map_pow, h₂, one_pow]
    exact (norm_valuation_one _).mp h
  have htw := hilbertSymbol_eq_one_of_valuation_eq_one h₂E ht hw'
  have : Valuation.HasExtension (valuation F) (valuation E) := by
    constructor
    intro x y
    simp only [Valuation.comap_apply]
    rw [← Valuation.vle_iff_le, ← Valuation.vle_iff_le]
    exact (ValuativeExtension.vle_iff_vle (B := E) x y).symm
  rw [map_div, div_eq_one, show b = Units.map (algebraMap F E).toMonoidHom (π ^ k) from rfl,
    RegularBlock.hilbertSymbol_algebraMap_right] at htw
  have hneg := hilbert_uniformizer (x := normUnits F E t * (-1) ^ m) h₂ (by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_mul,
      map_pow, Valuation.map_neg, map_one, one_pow, mul_one]
    exact (norm_valuation_one t).mpr ht) hns
  rw [hilbertSymbol_mul_left, hilbertSymbol_comm ((-1 : Fˣ) ^ m), map_pow,
    hilbertSymbol_comm π (-1)] at hneg
  rw [htw, map_zpow, eval_unramified (hilbertSymbol F (-1))
    (fun _ => hilbertSymbol_eq_one_of_valuation_eq_one h₂ (by simp)), eval_unramified χ hu,
    hr, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← mul_zpow, hneg,
    Units.val_zpow_eq_zpow_val, hzneg]
  rcases k with k | k <;> simp [← inv_pow]

end Langlands.KazhdanPatterson.EllipticStar
