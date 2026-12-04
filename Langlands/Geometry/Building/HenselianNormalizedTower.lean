import Langlands.Geometry.Building.HenselianExtensionValuation
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Compatibility of separately normalized valuations in a tower -/

noncomputable section

universe u

open Langlands.FieldTheory Langlands.GroupScheme.SU3Root

namespace Langlands.Geometry.Building

set_option autoImplicit false

variable {k : Type u} [Field k]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  (L M : Type u) [Field L] [Field M] [Algebra k L] [Algebra k M] [Algebra L M]
  [IsScalarTower k L M] [Algebra.IsSeparable k L] [Algebra.IsSeparable k M]
  [Algebra.IsSeparable L M] [FiniteDimensional k L] [FiniteDimensional k M]
  [FiniteDimensional L M]

local notation "vL" => henselianExtensionValuation hv hH L
local notation "hvL" => henselianExtensionValuation_surjective hv hH L
local notation "hHL" => henselianExtensionValuation_henselian hv hH L

/-- Integer normalization of the prolonged valuation on the top field is
independent of whether it is taken directly or through an intermediate field. -/
theorem henselianExtensionValuation_normalized_tower :
    henselianExtensionValuation hvL hHL M = henselianExtensionValuation hv hH M := by
  apply Langlands.Global.AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective
    _ (henselianExtensionValuation_surjective hvL hHL M)
    (henselianExtensionValuation_surjective hv hH M)
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
  rw [henselianExtensionValuation_valuationSubring, henselianExtensionValuation_valuationSubring]
  ext x
  rw [mem_henselianSeparableIntegers, mem_henselianSeparableIntegers,
    henselianExtensionValuation_tower hv hH L M x]
  have he : 0 < (henselianRamificationIndex hv hH L : ℝ) :=
    Nat.cast_pos.mpr (henselianRamificationIndex_spec hv hH L).1
  have h := (scaleTop_strictMono he).le_iff_le (a := 0)
    (b := henselianSeparableAddValuation v hH M x)
  rwa [map_zero] at h

/-- The ramification index in the normalized tower is the product of the two
successive ramification indices. -/
theorem henselianRamificationIndex_tower :
    henselianRamificationIndex hv hH M =
      henselianRamificationIndex hvL hHL M * henselianRamificationIndex hv hH L := by
  obtain ⟨x, hx⟩ := hv (WithZero.exp 1)
  have h := congrArg (fun w : Valuation M (WithZero (Multiplicative ℤ)) =>
    w (algebraMap L M (algebraMap k L x)))
    (henselianExtensionValuation_normalized_tower hv hH L M)
  change henselianExtensionValuation hvL hHL M (algebraMap L M (algebraMap k L x)) =
    henselianExtensionValuation hv hH M (algebraMap L M (algebraMap k L x)) at h
  rw [henselianExtensionValuation_algebraMap, henselianExtensionValuation_algebraMap,
    ← pow_mul, ← IsScalarTower.algebraMap_apply k L M, henselianExtensionValuation_algebraMap,
    hx, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at h
  have h' := WithZero.exp_injective h
  simp only [nsmul_eq_mul, mul_one] at h'
  have h'' : ((henselianRamificationIndex hv hH M : ℕ) : ℤ) =
      ((henselianRamificationIndex hvL hHL M : ℕ) : ℤ) *
        ((henselianRamificationIndex hv hH L : ℕ) : ℤ) := by
    push_cast at h'
    first | linear_combination h' | linear_combination -h'
  exact_mod_cast h''

end Langlands.Geometry.Building
