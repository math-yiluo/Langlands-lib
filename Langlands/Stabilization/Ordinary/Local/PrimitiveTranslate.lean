import Langlands.Global.Adelic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Simultaneous integral representatives with degree-one prime divisors -/

open Langlands.Global
open scoped NumberField

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A single exceptional set works for every rational shift of the two
integral representatives, away from the prime divisors of its denominator. -/
def PrimitiveTranslateStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (a : Kˣ),
    ∃ x y : 𝓞 K, y ≠ 0 ∧ (x : K) = (a : K) * (y : K) ∧
      ∀ᶠ v : FinitePlace K in Filter.cofinite, ¬ v.asIdeal.absNorm.Prime →
        ∀ m n : ℤ, (n : 𝓞 K) ∉ v.asIdeal →
          (n : 𝓞 K) * x + m ∉ v.asIdeal ∧ (n : 𝓞 K) * y + m ∉ v.asIdeal

end Langlands.Stabilization.Ordinary.Local
