import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.Geometry.Building.CentralizerCoordinateCompatibility
import Langlands.FieldTheory.HenselianSeparableIntegers
import Mathlib.RingTheory.Norm.Transitivity
import WeilConjectures.RingTheory.FiniteLocalHenselian

/-! # Integer normalization of the prolonged valuation -/

noncomputable section

universe u w

open Langlands.FieldTheory Langlands.GroupScheme.SU3Root

namespace Langlands.Geometry.Building

set_option autoImplicit false

variable {k : Type u} [Field k]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  (L : Type u) [Field L] [Algebra k L] [Algebra.IsSeparable k L] [FiniteDimensional k L]

local notation "ω" => henselianSeparableAddValuation v hH L
local notation "c" => henselianValueStep hv hH L
local notation "e" => henselianRamificationIndex hv hH L

private theorem exists_order {x : L} (hx : x ≠ 0) :
    ∃ n : ℤ, ω x = (((n : ℝ) * c : ℝ) : WithTop ℝ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((ω).ne_top_iff.mpr hx)
  have h : r ∈ realValueSet ω := ⟨x, hr.symm⟩
  rw [(henselianValueStep_spec hv hH L).2] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hr.symm.trans (congrArg (fun t : ℝ => (t : WithTop ℝ)) hn.symm)⟩

private def extensionOrder (x : L) : ℤ := by
  classical
  exact if hx : x = 0 then 0 else (exists_order hv hH L hx).choose

private theorem extensionOrder_spec {x : L} (hx : x ≠ 0) :
    ω x = (((extensionOrder hv hH L x : ℝ) * c : ℝ) : WithTop ℝ) := by
  rw [extensionOrder, dite_eq_right hx]
  exact (exists_order hv hH L hx).choose_spec

private theorem extensionOrder_eq {x : L} (hx : x ≠ 0) {n : ℤ}
    (hn : ω x = (((n : ℝ) * c : ℝ) : WithTop ℝ)) : extensionOrder hv hH L x = n := by
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (ne_of_gt (henselianValueStep_spec hv hH L).1)
  exact WithTop.coe_injective ((extensionOrder_spec hv hH L hx).symm.trans hn)

private theorem extensionOrder_le {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ω x ≤ ω y) : extensionOrder hv hH L x ≤ extensionOrder hv hH L y := by
  rw [extensionOrder_spec hv hH L hx, extensionOrder_spec hv hH L hy, WithTop.coe_le_coe,
    mul_le_mul_iff_of_pos_right (henselianValueStep_spec hv hH L).1, Int.cast_le] at hxy
  exact hxy

/-- The normalized extension of the integer valuation, using the positive generator
of the finite separable value group as the unit of additive order. -/
def henselianExtensionValuation : Valuation L (WithZero (Multiplicative ℤ)) := by
  classical
  refine {
    toFun := fun x => if x = 0 then 0 else WithZero.exp (-extensionOrder hv hH L x)
    map_zero' := ?_
    map_one' := ?_
    map_mul' := ?_
    map_add_le_max' := ?_ }
  · simp
  · rw [ite_eq_right one_ne_zero, extensionOrder_eq hv hH L one_ne_zero (n := 0)]
    · simp
    · rw [AddValuation.map_one, Int.cast_zero, zero_mul, WithTop.coe_zero]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy), ← WithZero.exp_add,
      extensionOrder_eq hv hH L (mul_ne_zero hx hy)
        (n := extensionOrder hv hH L x + extensionOrder hv hH L y)]
    · rw [neg_add]
    · rw [AddValuation.map_mul, extensionOrder_spec hv hH L hx, extensionOrder_spec hv hH L hy,
        ← WithTop.coe_add, Int.cast_add, add_mul]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp [hxy]
    rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
    rcases min_le_iff.mp ((ω).map_add x y) with h | h
    · exact le_max_of_le_left (WithZero.exp_le_exp.mpr (neg_le_neg (extensionOrder_le hv hH L hx hxy h)))
    · exact le_max_of_le_right (WithZero.exp_le_exp.mpr (neg_le_neg (extensionOrder_le hv hH L hy hxy h)))

local notation "vL" => henselianExtensionValuation hv hH L

private theorem henselianExtensionValuation_apply {x : L} (hx : x ≠ 0) :
    vL x = WithZero.exp (-extensionOrder hv hH L x) := ite_eq_right hx

/-- The normalized valuation attains every integer value and zero. -/
theorem henselianExtensionValuation_surjective : Function.Surjective vL := by
  intro z
  induction z using WithZero.expRecOn with
  | zero => exact ⟨0, (vL).map_zero⟩
  | exp n =>
    have hn : (↑(-n) * c : ℝ) ∈ valueLattice c := ⟨-n, rfl⟩
    rw [← (henselianValueStep_spec hv hH L).2] at hn
    obtain ⟨x, hx⟩ := hn
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hx
      exact WithTop.top_ne_coe hx
    refine ⟨x, ?_⟩
    rw [henselianExtensionValuation_apply hv hH L hx0, extensionOrder_eq hv hH L hx0 hx, neg_neg]

/-- On nonzero elements, the separately normalized order is `e` times the
common prolonged order. -/
theorem henselianExtensionValuation_log {x : L} (hx : x ≠ 0) :
    (((-WithZero.log (vL x) : ℤ) : ℝ) : WithTop ℝ) = scaleTop (e : ℝ) (ω x) := by
  rw [henselianExtensionValuation_apply hv hH L hx, WithZero.log_exp, neg_neg,
    extensionOrder_spec hv hH L hx, scaleTop_coe]
  congr 1
  calc
    (extensionOrder hv hH L x : ℝ) = (extensionOrder hv hH L x : ℝ) * ((e : ℝ) * c) := by
      rw [(henselianRamificationIndex_spec hv hH L).2, mul_one]
    _ = (e : ℝ) * ((extensionOrder hv hH L x : ℝ) * c) := by ring

/-- Restricting the integer valuation to the base field raises the base value to
the ramification index. -/
theorem henselianExtensionValuation_algebraMap (x : k) :
    vL (algebraMap k L x) = v x ^ e := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero, map_zero, zero_pow (henselianRamificationIndex_spec hv hH L).1.ne']
  have hxL := (algebraMap k L).injective.ne hx
  rw [map_zero] at hxL
  have hlog := henselianExtensionValuation_log hv hH L hxL
  rw [henselianSeparableAddValuation_base v hH L hx, scaleTop_coe, WithTop.coe_inj] at hlog
  have hint : -WithZero.log (vL (algebraMap k L x)) = -(e : ℤ) * WithZero.log (v x) := by
    apply Int.cast_injective (α := ℝ)
    push_cast at hlog ⊢
    simpa only [neg_mul, mul_neg] using hlog
  calc
    vL (algebraMap k L x) = WithZero.exp (WithZero.log (vL (algebraMap k L x))) :=
      (WithZero.exp_log ((vL).ne_zero_iff.mpr hxL)).symm
    _ = WithZero.exp (e • WithZero.log (v x)) := by
      congr 1
      rw [nsmul_eq_mul]
      linarith
    _ = v x ^ e := by rw [WithZero.exp_nsmul, WithZero.exp_log (v.ne_zero_iff.mpr hx)]

/-- Integer normalization preserves the valuation ring of the prolonged real order. -/
theorem henselianExtensionValuation_valuationSubring :
    (vL).valuationSubring = henselianSeparableIntegers v hH L := by
  ext x
  change vL x ≤ 1 ↔ 0 ≤ ω x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, AddValuation.map_zero]
    exact iff_of_true zero_le_one le_top
  rw [henselianExtensionValuation_apply hv hH L hx, WithZero.exp_le_one_iff, neg_nonpos,
    extensionOrder_spec hv hH L hx, ← WithTop.coe_zero, WithTop.coe_le_coe,
    mul_nonneg_iff_of_pos_right (henselianValueStep_spec hv hH L).1]
  exact_mod_cast Iff.rfl

/-- The normalized valuation ring is Henselian, since the finite prolonged valuation
ring is a local algebra over the Henselian base valuation ring. -/
theorem henselianExtensionValuation_henselian : HenselianLocalRing (vL).valuationSubring := by
  rw [henselianExtensionValuation_valuationSubring hv hH L]
  let : HenselianLocalRing v.valuationSubring := hH
  let := henselianSeparableIntegers_finite v hH L hv
  exact HenselianLocalRing.finite_local_henselian v.valuationSubring _

variable (M : Type w) [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
  [Algebra.IsSeparable k M] [Algebra.IsSeparable L M] [FiniteDimensional L M]

/-- In a tower, prolonged real orders from the two integer-normalized base fields
are related by the ramification index of the first step. -/
theorem henselianExtensionValuation_tower (x : M) :
    henselianSeparableAddValuation vL (henselianExtensionValuation_henselian hv hH L) M x =
      scaleTop (e : ℝ) (henselianSeparableAddValuation v hH M x) := by
  let w := henselianExtensionValuation_henselian hv hH L
  let ω₁ := henselianSeparableAddValuation vL w M
  let ω₂ := henselianSeparableAddValuation v hH M
  rcases eq_or_ne x 0 with rfl | hx
  · change ω₁ 0 = scaleTop (e : ℝ) (ω₂ 0)
    rw [ω₁.map_zero, ω₂.map_zero, scaleTop_top]
  apply IntegerValuation.nsmul_withTop_injective (m := Module.finrank L M) Module.finrank_pos
  change Module.finrank L M • ω₁ x = Module.finrank L M • scaleTop (e : ℝ) (ω₂ x)
  rw [← henselianSeparableAddValuation_norm vL w M, ← map_nsmul,
    henselianSeparableAddValuation_base vL w M (Algebra.norm_ne_zero_iff.mpr hx),
    henselianExtensionValuation_log hv hH L (Algebra.norm_ne_zero_iff.mpr hx)]
  congr 1
  let : FiniteDimensional k M := FiniteDimensional.trans k L M
  apply IntegerValuation.nsmul_withTop_injective (m := Module.finrank k L) Module.finrank_pos
  change Module.finrank k L • ω (Algebra.norm L x) =
    Module.finrank k L • (Module.finrank L M • henselianSeparableAddValuation v hH M x)
  rw [← henselianSeparableAddValuation_norm v hH L, ← mul_smul,
    Module.finrank_mul_finrank, ← henselianSeparableAddValuation_norm v hH M,
    ← Algebra.norm_norm (R := k) (S := L) (a := x), IsScalarTower.algebraMap_apply k L M]
  exact (henselianSeparableAddValuation_algHom v hH M (IsScalarTower.toAlgHom k L M) _).symm

end Langlands.Geometry.Building
