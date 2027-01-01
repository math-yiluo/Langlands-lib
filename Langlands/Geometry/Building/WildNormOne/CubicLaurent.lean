import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.LocalField.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-! # The tame cubic extension of Laurent fields over four constants -/

noncomputable section

open scoped ValuativeRel

namespace Langlands.Geometry.Building.WildNormOne

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- Laurent coordinates on the two fields in which the inclusion is substitution
of the cube of the upper variable for the lower variable. -/
def CubicLaurentPair (F l : Type) [Field F] [Field l] [ValuativeRel F] [ValuativeRel l]
    [Algebra F l] (t : Fˣ) (s : lˣ) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k 2)
    (f : F ≃+* LaurentSeries k) (g : l ≃+* LaurentSeries k),
    Nat.card k = 4 ∧
    (∀ x y : F, f x ≤ᵥ f y ↔ x ≤ᵥ y) ∧
    (∀ x y : l, g x ≤ᵥ g y ↔ x ≤ᵥ y) ∧
    f t = (PowerSeries.X : PowerSeries k) ∧ g s = (PowerSeries.X : PowerSeries k) ∧
    ∀ a : PowerSeries k, g (algebraMap F l (f.symm a)) =
      (PowerSeries.expand 3 (by decide) a : PowerSeries k)

/-- Existence of the tame cyclic cubic with both uniformizers and a primitive
cube root in the lower field. The orders are separately normalized. -/
def CubicLaurentStatement : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F) (_ : CharP F 2)
    (l : Type) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
    (_ : IsNonarchimedeanLocalField l) (_ : CharP l 2)
    (_ : Algebra F l) (_ : FiniteDimensional F l) (_ : IsGalois F l)
    (t : Fˣ) (s : lˣ) (ζ : F),
    CubicLaurentPair F l t s ∧ ζ ^ 2 + ζ + 1 = 0 ∧
    algebraMap F l t = (s : l) ^ 3 ∧ localFieldOrder F t = 1 ∧ localFieldOrder l s = 1 ∧
    Module.finrank F l = 3 ∧ IsValuationExtension F l ∧ IsRamificationIndex F l 3 ∧
    ¬ ringChar 𝓀[F] ∣ 3

end Langlands.Geometry.Building.WildNormOne
