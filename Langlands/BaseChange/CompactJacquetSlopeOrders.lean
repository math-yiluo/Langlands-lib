import Langlands.BaseChange.CompactJacquetObtuseCutoff
import Langlands.BaseChange.CompactJacquetSlopeChambers

/-! # The Jacquet slope chamber in determinant orders -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

local notation "T" => LocalFieldData.ofInstances F

/-- General linear elements whose eigenvalues all have one valuation. -/
def compactJacquetSingleSlopeSet (n : ℕ) : Set (GeneralLinear n F) :=
  {g | ∃ a : Fˣ, g ∈ compactSlopeSet n a⁻¹ n}

/-- The block determinant orders of a Levi point. -/
def compactJacquetBlockOrders (m : B.Levi F) : Fin B.length → ℤ :=
  fun i => (T).ord (determinant (m i) : Fˣ)

private theorem ord_lt_iff_valuation_lt (a b : Fˣ) :
    (T).ord (b : F) < (T).ord (a : F) ↔ valuation F (a : F) < valuation F (b : F) := by
  have ha := (T).discreteValuation.ne_zero_iff.mpr a.ne_zero
  have hb := (T).discreteValuation.ne_zero_iff.mpr b.ne_zero
  change -WithZero.log ((T).discreteValuation (b : F)) < -WithZero.log ((T).discreteValuation (a : F))
    ↔ _
  rw [neg_lt_neg_iff, WithZero.log_lt_log ha hb]
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).toOrderIso.lt_iff_lt

private theorem ord_units_pow (a : Fˣ) (k : ℕ) :
    (T).ord ((a : F) ^ k) = (T).ord (a : F) * k := by
  change ((T).ordUnits (a ^ k)).toAdd = ((T).ordUnits a).toAdd * k
  rw [map_pow, Int.toAdd_pow]

private theorem slope_lt_iff_valuation_lt (a b : Fˣ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ((T).ord (b : F) : ℚ) / s < ((T).ord (a : F) : ℚ) / r ↔
      valuation F ((a : F) ^ s) < valuation F ((b : F) ^ r) := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  rw [div_lt_div_iff₀ hs' hr']
  have h := ord_lt_iff_valuation_lt (a ^ s) (b ^ r)
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ord_units_pow, ord_units_pow] at h
  exact (by exact_mod_cast h :
    ((T).ord (b : F) : ℚ) * r < ((T).ord (a : F) : ℚ) * s ↔ _)

private theorem order_eq_of_single_slope {r : ℕ} (hr : 0 < r) (a : Fˣ) {x : GeneralLinear r F}
    (hx : x ∈ compactSlopeSet r a⁻¹ r) :
    (T).ord (determinant x : Fˣ) = (T).ord (a : F) := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : (T).ord (a⁻¹ : Fˣ) = -(T).ord (a : F) := by
    rw [Units.val_inv_eq_inv_val, (T).ord_inv]
  have h := determinantOrder_of_mem_compactSlopeSet hc hx
  rw [mul_comm ((T).ord (a : F))] at h
  exact mul_left_cancel₀ hr' h

/-- The ordinary chamber consists of equal-slope blocks with strictly decreasing
centered determinant slopes in block order. -/
def CompactJacquetSlopeOrdersStatement : Prop :=
  ∀ m : B.Levi F, m ∈ compactJacquetSlopeChamber B ↔
    (∀ i, m i ∈ compactJacquetSingleSlopeSet (B.size i)) ∧
      StrictAnti (compactJacquetCenteredSlope B (compactJacquetBlockOrders B m))

theorem mem_compactJacquetSlopeChamber_iff_orders : CompactJacquetSlopeOrdersStatement (F := F) B :=
  fun m => by
    have hlt (a : Fin B.length → Fˣ) (ha : ∀ i, m i ∈ compactSlopeSet (B.size i) (a i)⁻¹ (B.size i))
        (i j : Fin B.length) :
        compactJacquetCenteredSlope B (compactJacquetBlockOrders B m) j <
          compactJacquetCenteredSlope B (compactJacquetBlockOrders B m) i ↔
        valuation F ((a i : F) ^ B.size j) < valuation F ((a j : F) ^ B.size i) := by
      unfold compactJacquetCenteredSlope
      rw [sub_lt_sub_iff_right]
      change ((T).ord (determinant (m j) : Fˣ) : ℚ) / B.size j <
        ((T).ord (determinant (m i) : Fˣ) : ℚ) / B.size i ↔ _
      rw [order_eq_of_single_slope (B.positive j) (a j) (ha j),
        order_eq_of_single_slope (B.positive i) (a i) (ha i)]
      exact slope_lt_iff_valuation_lt (a i) (a j) (B.positive i) (B.positive j)
    constructor
    · rintro ⟨a, ha, ho⟩
      exact ⟨fun i => ⟨a i, ha i⟩, fun i j hij => (hlt a ha i j).mpr (ho i j hij)⟩
    · rintro ⟨hm, ho⟩
      choose a ha using hm
      exact ⟨a, ha, fun i j hij => (hlt a ha i j).mp (ho hij)⟩

end Langlands.BaseChange
