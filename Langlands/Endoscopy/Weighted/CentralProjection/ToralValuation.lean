import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Character valuations through central isogenies -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open ValuativeRel

universe u v

/-- All geometric characters have strictly positive additive order. -/
def Positive {E : Type u} [Field E] [ValuativeRel E] {X : Type v} [AddCommGroup X]
    (x : X →+ E) : Prop := ∀ χ, valuation E (x χ) < 1

/-- A common denominator for lifting characters against pullback. -/
def UnitCokernel {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] (p : ℕ)
    (f : X →+ Y) : Prop := ∃ n : ℕ, ¬ p ∣ n ∧ ∀ χ : Y, n • χ ∈ f.range

/-- Differential of the torus multiplication map in character coordinates. -/
def Splits {E : Type u} [Field E] {X Z D : Type v} [AddCommGroup X] [AddCommGroup Z]
    [AddCommGroup D] (f : X →+ Z × D) (x : X →+ E) (z : Z →+ E) (d : D →+ E) : Prop :=
  ∀ χ, x χ = z (f χ).1 + d (f χ).2

/-- Prime-to-residue-characteristic isogenies preserve and reflect positivity,
including both components of a product. -/
def ToralValuationStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] (p : ℕ)
    [CharP (IsLocalRing.ResidueField (valuation E).integer) p],
    (∀ n : ℕ, ¬ p ∣ n → valuation E (n : E) = 1) ∧
    (∀ {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y),
      (¬ p ∣ f.range.index → UnitCokernel p f) ∧
      (UnitCokernel p f → ∀ y : Y →+ E, Positive (y.comp f) ↔ Positive y)) ∧
    ∀ {X Z D : Type v} [AddCommGroup X] [AddCommGroup Z] [AddCommGroup D]
      (f : X →+ Z × D), UnitCokernel p f →
      ∀ (x : X →+ E) (z : Z →+ E) (d : D →+ E), Splits f x z d →
        (Positive x ↔ Positive z ∧ Positive d)

end Langlands.Endoscopy.Weighted.CentralProjection
