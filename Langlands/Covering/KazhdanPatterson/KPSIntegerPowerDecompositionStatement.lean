import Langlands.Global.Arithmetic.SUnitIndex
import Langlands.Global.Factors.HeckeDivisor

/-! # The S-integer factorization used for the rank-two inducing torus -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)
open Langlands.Global.HeckeDivisor (principalDivisor)
open scoped NumberField

universe u

/-- In the principal ideal case, a nonzero field element whose orders outside `S`
are divisible by `n` is an `n`-th power times an `S`-unit, and conversely.
The place condition is that of the rank-two inducing torus in §II.3, p. 128. -/
def KPSIntegerPowerDecompositionStatement : Prop := by
  classical
  exact ∀ (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) [NeZero n],
    IsPrincipalIdealRing (Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K) →
    ∀ a : Kˣ,
      (∀ v ∉ S, (n : ℤ) ∣ principalDivisor a v) ↔
        ∃ b : Kˣ, ∃ e : sUnits K S, a = b ^ n * (e : Kˣ)

end Langlands.KazhdanPatterson
