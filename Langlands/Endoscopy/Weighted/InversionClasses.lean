import Langlands.Endoscopy.Weighted.RegularSupport
import Langlands.LocalField.ResidueNormalization
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitPowerIndexFormulas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Rational classes of the split torus twisted by inversion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Inversion
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField.LocalField

universe u

variable (F : Type u) [Field F]

def twist : TwistedSpace Fˣ Fˣ := TwistedSpace.ofAut (MulEquiv.inv Fˣ)

abbrev squares := (powMonoidHom 2 : Fˣ →* Fˣ).range
abbrev Classes := Fˣ ⧸ squares F

theorem conj (x δ : Fˣ) : (twist F).conj x δ = δ / x ^ 2 := by
  change x⁻¹ * δ * x⁻¹ = _
  rw [div_eq_mul_inv, pow_two, mul_inv_rev]
  ac_rfl

theorem class_eq (δ ε : Fˣ) :
    (QuotientGroup.mk δ : Classes F) = QuotientGroup.mk ε ↔
      (twist F).IsConjugate ⊤ δ ε := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨x, hx⟩
    change x ^ 2 = δ⁻¹ * ε at hx
    exact ⟨x⁻¹, trivial, by rw [conj, inv_pow, div_inv_eq_mul, hx, mul_inv_cancel_left]⟩
  · rintro ⟨x, _, rfl⟩
    refine ⟨x⁻¹, ?_⟩
    change (x⁻¹) ^ 2 = _
    rw [conj, inv_pow, div_eq_mul_inv, inv_mul_cancel_left]

theorem centralizer (δ : Fˣ) :
    (twist F).centralizer δ = (powMonoidHom 2 : Fˣ →* Fˣ).ker := by
  ext x
  change (twist F).conj x δ = δ ↔ x ^ 2 = 1
  rw [conj, div_eq_mul_inv]
  constructor
  · intro h
    exact inv_eq_one.mp (mul_left_cancel (h.trans (mul_one δ).symm))
  · intro h
    rw [h, inv_one, mul_one]

variable [CharZero F]

theorem card_kernel : Nat.card (powMonoidHom 2 : Fˣ →* Fˣ).ker = 2 := by
  have h : IsPrimitiveRoot (-1 : F) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  exact h.card_rootsOfUnity

theorem component (δ : Fˣ) : (⊥ : Subgroup Fˣ).relIndex ((twist F).centralizer δ) = 2 := by
  rw [Subgroup.relIndex_bot_left, centralizer, card_kernel]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

abbrev O := (localIntegerValuation F).valuationSubring
abbrev K := (O F).unitGroup
abbrev UnitClasses := (O F)ˣ ⧸ (powMonoidHom 2 : (O F)ˣ →* (O F)ˣ).range

theorem card_units (hp : 2 < ringChar (LocalField.ResidueField F)) :
    Nat.card (UnitClasses F) = 2 := by
  let v := localIntegerValuation F
  have he : (ofWithZeroValuation v).residueCharacteristic =
      ringChar (LocalField.ResidueField F) := by
    change ringChar (IsLocalRing.ResidueField v.valuationSubring) = _
    dsimp [v]
    rw [localIntegerValuation_valuationSubring_eq, localCompleteDVF_valuation_eq]
    rfl
  let _ : Fact (Nat.Coprime 2 (ofWithZeroValuation v).residueCharacteristic) :=
    ⟨Nat.coprime_comm.mp ((ofWithZeroValuation v).residueCharacteristic_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (he.symm ▸ hp)))⟩
  exact (mixed_unitIndex_of_coprime v (localIntegerValuation_surjective F) (n := 2)).trans
    (card_kernel F)

theorem card_classes (hp : 2 < ringChar (LocalField.ResidueField F)) :
    Nat.card (Classes F) = 4 := by
  let _ : Finite (Classes F) := finite_nthPowerQuotient_of_natCast_ne_zero F 2 (by norm_num)
  let A := (DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation
    (localIntegerValuation F)).valuationSubring
  let _ : Finite (Aˣ ⧸ (powMonoidHom 2 : Aˣ →* Aˣ).range) := by
    change Finite (UnitClasses F)
    exact Nat.finite_of_card_ne_zero (by rw [card_units F hp]; decide)
  exact (fieldIndex_eq_mul_unitIndex (localIntegerValuation F) 2).trans
    (congrArg (2 * ·) (card_units F hp))

def unitInclusion : (O F)ˣ →* Fˣ :=
  (K F).subtype.comp (O F).unitGroupMulEquiv.symm.toMonoidHom

def unitClass : (O F)ˣ →* Classes F := (QuotientGroup.mk' (squares F)).comp (unitInclusion F)

omit [CharZero F] in
theorem square_mem_iff (x : Fˣ) : x ^ 2 ∈ K F ↔ x ∈ K F := by
  simp only [K, O, Valuation.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow]
  exact pow_eq_one_iff_of_nonneg zero_le (by decide)

omit [CharZero F] in
theorem unitClass_ker :
    (unitClass F).ker = (powMonoidHom 2 : (O F)ˣ →* (O F)ˣ).range := by
  have inj : Function.Injective (unitInclusion F) :=
    Subtype.val_injective.comp (O F).unitGroupMulEquiv.symm.injective
  ext u
  change (QuotientGroup.mk (unitInclusion F u) : Classes F) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨x, hx⟩
    change x ^ 2 = unitInclusion F u at hx
    have h : x ∈ K F :=
      (square_mem_iff F x).mp (hx.symm ▸ ((O F).unitGroupMulEquiv.symm u).property)
    let a : K F := ⟨x, h⟩
    refine ⟨(O F).unitGroupMulEquiv a, inj ?_⟩
    change unitInclusion F ((O F).unitGroupMulEquiv a ^ 2) = _
    rw [map_pow, show unitInclusion F ((O F).unitGroupMulEquiv a) = x from
      congrArg Subtype.val ((O F).unitGroupMulEquiv.symm_apply_apply a), hx]
  · rintro ⟨x, rfl⟩
    exact ⟨unitInclusion F x, (map_pow (unitInclusion F) x 2).symm⟩

theorem card_support (hp : 2 < ringChar (LocalField.ResidueField F)) :
    Nat.card (unitClass F).range = 2 := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (unitClass F)).toEquiv,
    unitClass_ker]
  exact card_units F hp

omit [CharZero F] in
theorem supported (x : Fˣ) (hx : x ∈ K F) :
    (QuotientGroup.mk x : Classes F) ∈ (unitClass F).range := by
  let a : K F := ⟨x, hx⟩
  refine ⟨(O F).unitGroupMulEquiv a, ?_⟩
  exact congrArg (fun b : K F => (QuotientGroup.mk b.val : Classes F))
    ((O F).unitGroupMulEquiv.symm_apply_apply a)

/-- Choose a unit representative whenever the rational class meets the unit. -/
structure Representatives where
  δ : Classes F → Fˣ
  section_eq : ∀ r, (QuotientGroup.mk (δ r) : Classes F) = r
  adapted : ∀ r ∈ (unitClass F).range, δ r ∈ K F

omit [CharZero F] in
theorem exists_representatives : Nonempty (Representatives F) := by
  have h (r : Classes F) : ∃ x : Fˣ, (QuotientGroup.mk x : Classes F) = r ∧
      (r ∈ (unitClass F).range → x ∈ K F) := by
    by_cases hr : r ∈ (unitClass F).range
    · obtain ⟨u, hu⟩ := hr
      exact ⟨unitInclusion F u, hu, fun _ => ((O F).unitGroupMulEquiv.symm u).property⟩
    · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective r
      exact ⟨x, hx, fun hh => (hr hh).elim⟩
  choose δ hd ha using h
  exact ⟨δ, hd, ha⟩

namespace Representatives
variable {F} (D : Representatives F)

omit [CharZero F] in
theorem matching : MatchingRepresentatives (twist F) ⊤ Set.univ D.δ where
  mem _ := Set.mem_univ _
  covers x _ := ⟨QuotientGroup.mk x, (class_eq F _ _).mp (D.section_eq _)⟩
  separates r s h := (D.section_eq r).symm.trans (((class_eq F _ _).mpr h).trans (D.section_eq s))

omit [CharZero F] in
theorem support_iff (r : Classes F) (x : Fˣ) :
    (twist F).conj x (D.δ r) ∈ K F ↔ r ∈ (unitClass F).range ∧ x ∈ K F := by
  constructor
  · intro h
    have hr := supported F _ h
    rw [← (class_eq F _ _).mpr ⟨x, trivial, rfl⟩, D.section_eq] at hr
    refine ⟨hr, (square_mem_iff F x).mp ?_⟩
    rw [conj] at h
    simpa using (K F).div_mem (D.adapted r hr) h
  · rintro ⟨hr, hx⟩
    rw [conj]
    exact (K F).div_mem (D.adapted r hr) ((square_mem_iff F x).mpr hx)

end Representatives
end Langlands.Endoscopy.Weighted.Inversion
