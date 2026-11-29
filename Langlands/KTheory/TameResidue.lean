import Langlands.KTheory.MilnorK2
import Langlands.KTheory.TameSymbol
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# The tame residue homomorphism on Milnor K₂

For a valuation `v : Valuation F ℤᵐ⁰` on a field, the tame pairing `tameSymbol v` with
values in the units of the residue field of `v.valuationSubring` is bimultiplicative and
trivial on pairs of units summing to one (Milnor, *Introduction to Algebraic K-Theory*,
Lemma 11.5). It is therefore a Steinberg symbol, `tameSteinbergSymbol v`, and
`MilnorK2.lift` turns it into the homomorphism `MilnorK2.tameResidue v`.
-/

open scoped WithZero

namespace Langlands.KTheory

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

private theorem tameSymbolUnit_mul_left (a a' b : Fˣ) :
    tameSymbolUnit v (a * a') b = tameSymbolUnit v a b * tameSymbolUnit v a' b := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_tameSymbolUnit, valuationOrder_mul, add_mul, neg_add,
    zpow_add, mul_zpow]
  ac_rfl

private theorem tameSymbolUnit_mul_right (a b b' : Fˣ) :
    tameSymbolUnit v a (b * b') = tameSymbolUnit v a b * tameSymbolUnit v a b' := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_tameSymbolUnit, valuationOrder_mul, mul_add, zpow_add,
    mul_zpow]
  simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem tameSymbolUnit_swap (a b : Fˣ) :
    tameSymbolUnit v b a = (tameSymbolUnit v a b)⁻¹ := by
  have hsign : (-1 : Fˣ)⁻¹ = -1 := Units.ext (by simp)
  apply Subtype.ext
  simp only [Subgroup.coe_inv, coe_tameSymbolUnit, mul_inv_rev]
  rw [← inv_zpow (-1 : Fˣ), hsign, ← zpow_neg b, ← zpow_neg a, neg_neg,
    mul_comm (valuationOrder v b) (valuationOrder v a)]
  ac_rfl

/-- The tame pairing is multiplicative in its first argument. -/
theorem tameSymbol_mul_left (a a' b : Fˣ) :
    tameSymbol v (a * a') b = tameSymbol v a b * tameSymbol v a' b := by
  rw [tameSymbol, tameSymbolUnit_mul_left, map_mul]
  rfl

/-- The tame pairing is multiplicative in its second argument. -/
theorem tameSymbol_mul_right (a b b' : Fˣ) :
    tameSymbol v a (b * b') = tameSymbol v a b * tameSymbol v a b' := by
  rw [tameSymbol, tameSymbolUnit_mul_right, map_mul]
  rfl

/-- Exchanging the arguments of the tame pairing inverts its value. -/
theorem tameSymbol_swap (a b : Fˣ) :
    tameSymbol v b a = (tameSymbol v a b)⁻¹ := by
  simp only [tameSymbol, tameSymbolUnit_swap v a b, map_inv]

/-- A valuation-ring unit `u` with `v (u - 1) < 1` reduces to one in the residue field. -/
private theorem reduce_eq_one_of_sub_lt_one (u : v.valuationSubring.unitGroup)
    (hu : v (((u : Fˣ) : F) - 1) < 1) :
    v.valuationSubring.unitGroupToResidueFieldUnits u = 1 := by
  rw [← MonoidHom.mem_ker, ValuationSubring.ker_unitGroupToResidueFieldUnits,
    Subgroup.mem_comap, ValuationSubring.mem_principalUnitGroup_iff]
  exact v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mp hu

/-- The tame pairing is trivial when its first argument `a` satisfies `v (a - 1) < 1`. -/
theorem tameSymbol_principalUnit_left (a b : Fˣ) (ha : v ((a : F) - 1) < 1) :
    tameSymbol v a b = 1 := by
  have hav : v (a : F) = 1 := by
    rw [← map_one v]
    exact v.map_eq_of_sub_lt (by simpa using ha)
  let u : v.valuationSubring.unitGroup :=
    ⟨a, (Valuation.mem_unitGroup_iff F v a).mpr hav⟩
  change tameSymbol v (u : Fˣ) b = 1
  rw [tameSymbol_unitGroup_left, reduce_eq_one_of_sub_lt_one v u ha, one_zpow]

/-- The complementary-pair law when the first entry has positive order. -/
private theorem tameSymbol_steinberg_of_lt (a b : Fˣ) (hab : (a : F) + (b : F) = 1)
    (ha : v (a : F) < 1) : tameSymbol v a b = 1 := by
  rw [tameSymbol_swap v b a, inv_eq_one]
  apply tameSymbol_principalUnit_left
  have hb : (b : F) - 1 = -(a : F) := by rw [← hab]; ring
  simpa [hb] using ha

/-- The complementary-pair law when the first entry has negative order. -/
private theorem tameSymbol_steinberg_of_gt (a b : Fˣ) (hab : (a : F) + (b : F) = 1)
    (ha : 1 < v (a : F)) : tameSymbol v a b = 1 := by
  have hb : (b : F) = 1 - (a : F) := eq_sub_of_add_eq (by simpa [add_comm] using hab)
  have hv : v (b : F) = v (a : F) := by
    rw [hb]
    exact v.map_sub_eq_of_lt_right (by simpa using ha)
  have ho : valuationOrder v b = valuationOrder v a := by rw [valuationOrder, hv]; rfl
  have hratio : v ((-(b / a) : Fˣ) : F) = 1 := by
    simp [Units.val_div_eq_div_val, map_div₀, hv, (map_ne_zero v).mpr a.ne_zero]
  let ratio : v.valuationSubring.unitGroup :=
    ⟨-(b / a), (Valuation.mem_unitGroup_iff F v _).mpr hratio⟩
  have hreduce : v.valuationSubring.unitGroupToResidueFieldUnits ratio = 1 := by
    apply reduce_eq_one_of_sub_lt_one
    change v ((↑(-(b / a) : Fˣ) : F) - 1) < 1
    have hquotient : -((b : F) / (a : F)) - 1 = -((a : F)⁻¹) := by
      calc
        -((b : F) / (a : F)) - 1 = -(((a : F) + (b : F)) / (a : F)) := by
          rw [add_div, div_self a.ne_zero]
          ring
        _ = -((a : F)⁻¹) := by rw [hab, one_div]
    rw [Units.val_neg, Units.val_div_eq_div_val, hquotient, v.map_neg]
    exact (v.one_lt_val_iff a.ne_zero).mp ha
  let r := valuationOrder v a
  have heven : Even (r * r + r) := by
    simpa [mul_add] using Int.even_mul_succ_self r
  have hsign : (-1 : Fˣ) ^ (r * r) = (-1 : Fˣ) ^ (-r) := by
    have h : (-1 : Fˣ) ^ (r * r + r) = 1 := by
      apply Units.ext
      simpa only [Units.val_zpow_eq_zpow_val, Units.coe_neg_one, Units.val_one] using
        heven.neg_one_zpow (α := F)
    rwa [zpow_add, mul_eq_one_iff_eq_inv, ← zpow_neg] at h
  have hunit : tameSymbolUnit v a b = ratio ^ (-r) := by
    apply Subtype.ext
    simp only [coe_tameSymbolUnit, ho, Subgroup.coe_zpow]
    change (-1 : Fˣ) ^ (r * r) * a ^ r * b ^ (-r) = (-(b / a)) ^ (-r)
    rw [hsign, ← neg_one_mul (b / a), mul_zpow, div_zpow, div_eq_mul_inv,
      zpow_neg a, inv_inv]
    ac_rfl
  rw [tameSymbol, hunit, map_zpow, hreduce, one_zpow]

/-- The complementary-pair law: the tame pairing is trivial on units `a, b` with
`a + b = 1` in `F`. -/
theorem tameSymbol_of_add_eq_one (a b : Fˣ) (hab : (a : F) + (b : F) = 1) :
    tameSymbol v a b = 1 := by
  wlog h : v (a : F) ≤ v (b : F) generalizing a b
  · rw [tameSymbol_swap v b a, this b a (by simpa [add_comm] using hab) (le_of_not_ge h),
      inv_one]
  by_cases ha : v (a : F) < 1
  · exact tameSymbol_steinberg_of_lt v a b hab ha
  by_cases hb : 1 < v (b : F)
  · rw [tameSymbol_swap v b a, tameSymbol_steinberg_of_gt v b a
      (by simpa [add_comm] using hab) hb, inv_one]
  have ha' : v (a : F) = 1 := le_antisymm (h.trans (le_of_not_gt hb)) (le_of_not_gt ha)
  have hb' : v (b : F) = 1 := le_antisymm (le_of_not_gt hb) ((le_of_not_gt ha).trans h)
  let u : v.valuationSubring.unitGroup := ⟨a, (Valuation.mem_unitGroup_iff F v a).mpr ha'⟩
  let w : v.valuationSubring.unitGroup := ⟨b, (Valuation.mem_unitGroup_iff F v b).mpr hb'⟩
  exact tameSymbol_unitGroup_unitGroup v u w

/-- The tame pairing as a Steinberg symbol with values in the units of the residue field
of `v.valuationSubring`. -/
noncomputable def tameSteinbergSymbol :
    SteinbergSymbol F (IsLocalRing.ResidueField v.valuationSubring)ˣ where
  toFun := tameSymbol v
  map_mul_left' := tameSymbol_mul_left v
  map_mul_right' := tameSymbol_mul_right v
  steinberg' := tameSymbol_of_add_eq_one v

@[simp]
theorem tameSteinbergSymbol_apply (a b : Fˣ) :
    tameSteinbergSymbol v a b = tameSymbol v a b :=
  rfl

/-- The tame residue homomorphism from symbolic Milnor K₂ to the residue field units,
induced by the tame Steinberg symbol. -/
noncomputable def MilnorK2.tameResidue :
    MilnorK2 F →* (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  MilnorK2.lift (tameSteinbergSymbol v)

/-- On the generator `{a, b}` the tame residue homomorphism is the tame pairing. -/
@[simp]
theorem MilnorK2.tameResidue_symbol (a b : Fˣ) :
    MilnorK2.tameResidue v (MilnorK2.symbol F a b) = tameSymbol v a b :=
  MilnorK2.lift_symbol (tameSteinbergSymbol v) a b

/-- On `{u, π}` with `u` a valuation-ring unit and `π` of order one, the tame residue
homomorphism gives the reduction of `u`. -/
theorem MilnorK2.tameResidue_symbol_unitGroup_uniformizer (u : v.valuationSubring.unitGroup)
    (π : Fˣ) (hπ : valuationOrder v π = 1) :
    MilnorK2.tameResidue v (MilnorK2.symbol F (u : Fˣ) π) =
      v.valuationSubring.unitGroupToResidueFieldUnits u := by
  rw [MilnorK2.tameResidue_symbol, tameSymbol_unitGroup_uniformizer v u π hπ]

end Langlands.KTheory
