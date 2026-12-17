import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Analysis.Normed.Field.Ultra

/-! Comparison of a principal adic completion with a closed ultrametric unit ball. -/

namespace Langlands.AdicUnitBall

universe u v

/-- A dense ring map detecting the powers of a principal ideal identifies
the adic completion with the closed unit ball by a unique bounded extension. -/
def ComparisonStatement : Prop :=
  ∀ {R : Type u} [CommRing R] {K : Type v} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (π : R) (f : R →+* K),
    let I := Ideal.span {π}
    let c := ‖f π‖
    0 < c → c < 1 →
    (∀ (n : ℕ) (a : R), a ∈ I ^ n ↔ ‖f a‖ ≤ c ^ n) →
    (∀ x : K, ‖x‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ a : R, dist x (f a) < ε) →
    ∃ g : AdicCompletion I R →+* K,
      (∀ a, g (algebraMap R (AdicCompletion I R) a) = f a) ∧
      Function.Injective g ∧ (∀ x : K, x ∈ Set.range g ↔ ‖x‖ ≤ 1) ∧
      ∀ h : AdicCompletion I R →+* K,
        (∀ a, h (algebraMap R (AdicCompletion I R) a) = f a) →
        (∀ y, ‖h y‖ ≤ 1) → h = g

end Langlands.AdicUnitBall
