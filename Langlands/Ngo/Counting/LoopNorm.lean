import Langlands.GroupTheory.TwistCoinvariants
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Finite cyclic norms and lifts of local twists -/

namespace Langlands.Ngo.Counting

open GroupTheory Function

universe u v

/-- Product of `n` successive Frobenius translates beginning at `a`. -/
def frobeniusNorm {T : Type u} [CommGroup T] (σ : T ≃* T) (a : T) : ℕ → T
  | 0 => 1
  | n + 1 => a * σ (frobeniusNorm σ a n)

/-- For a quotient with periodic elements and Lang surjectivity on the kernel
for every positive power, torsion classes lift with finite cyclic norm one.
Trivial classes lift to coboundaries, with a periodic witness in the norm-one case. -/
def LoopNormStatement : Prop :=
  ∀ (T : Type u) [CommGroup T] (P : Type v) [CommGroup P]
    (σ : T ≃* T) (s : P ≃* P) (φ : T →* P),
    Surjective φ → (∀ a, φ (σ a) = s (φ a)) →
    (∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) →
    (∀ n : ℕ, 0 < n → ∀ k ∈ φ.ker, ∃ d ∈ φ.ker, k * σ^[n] d = d) →
    (∀ p, IsOfFinOrder (twistClass s p) ↔
      ∃ (a : T) (n : ℕ), φ a = p ∧ 0 < n ∧ frobeniusNorm σ a n = 1 ∧ IsPeriodicPt σ n a) ∧
    ∀ (a : T) (n : ℕ), frobeniusNorm σ a n = 1 →
      (twistClass s (φ a) = 1 ↔ ∃ d : T, a = d * (σ d)⁻¹ ∧ IsPeriodicPt σ n d)

end Langlands.Ngo.Counting
