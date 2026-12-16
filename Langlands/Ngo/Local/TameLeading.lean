import Langlands.LocalField.TameLaurent

/-! # Order and leading coefficient in tame coordinates -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative PowerSeries

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)

/-- The integral order in the coordinate parameter. -/
def tameOrder : Lˣ →* Multiplicative ℤ where
  toFun x := ofAdd (c.fieldEquiv x.val).order
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, map_mul, HahnSeries.order_mul_of_ne_zero]
    · rfl
    · simp

/-- The coefficient of the lowest nonzero term in the coordinate parameter. -/
def tameLeading : Lˣ →* Kˣ where
  toFun x := Units.mk0 (c.fieldEquiv x.val).leadingCoeff (by simp)
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [HahnSeries.leadingCoeff_mul])

/-- The chosen uniformizer as a field unit. -/
def tameParameter : Lˣ :=
  Units.mk0 c.u (by
    apply c.fieldEquiv.injective.ne_iff.mp
    rw [map_zero, c.map_u, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
    simp)

/-- Constant units in the extension through the base disc. -/
def tameConstant (K : Type u) (L : Type v) [Field K] [Field L] [Algebra (PowerSeries K) L] :
    Kˣ →* Lˣ := Units.map ((algebraMap (PowerSeries K) L).comp C).toMonoidHom

/-- Include the integral units in the extension field. -/
def integralUnit (K : Type u) (L : Type v) [Field K] [Field L] [Algebra (PowerSeries K) L] :
    (integralClosure (PowerSeries K) L)ˣ →* Lˣ :=
  Units.map (integralClosure (PowerSeries K) L).val.toMonoidHom

/-- Residue of a unit at the chosen branch. -/
def tameResidue : (integralClosure (PowerSeries K) L)ˣ →* Kˣ :=
  Units.map (constantCoeff.comp c.integerEquiv.toRingHom).toMonoidHom

/-- Leading term, integral units and rotation in a tame parameter. -/
def TameLeadingStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L),
    (tameOrder c (tameParameter c)).toAdd = 1 ∧ tameLeading c (tameParameter c) = 1 ∧
    (∀ a : Kˣ, tameOrder c (tameConstant K L a) = 1 ∧ tameLeading c (tameConstant K L a) = a) ∧
    (∀ x : Lˣ, tameOrder c x = 1 ↔ ∃ a, integralUnit K L a = x) ∧
    (∀ a, tameLeading c (integralUnit K L a) = tameResidue c a) ∧
    (∀ (ζ : Kˣ) (σ : L ≃ₐ[LaurentSeries K] L), IsGenerator c ζ σ →
      (Units.map σ.toMonoidHom (tameParameter c) = tameConstant K L ζ * tameParameter c) ∧
      (∀ a, Units.map σ.toMonoidHom (tameConstant K L a) = tameConstant K L a) ∧
      ∀ x, tameOrder c (Units.map σ.toMonoidHom x) = tameOrder c x ∧
        tameLeading c (Units.map σ.toMonoidHom x) = ζ ^ (tameOrder c x).toAdd * tameLeading c x)

end Langlands.Ngo.Local
