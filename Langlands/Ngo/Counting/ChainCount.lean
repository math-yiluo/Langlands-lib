import Langlands.Ngo.Counting.TwoOrbitMass
import Langlands.Ngo.Counting.TorusKernel

/-! # The twisted count of an infinite chain of projective lines -/

open Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t w

/-- The nodes incident to the component containing `r g` are indexed by
`c g` and its successor. Frobenius takes incident nodes to incident nodes. -/
def PreservesChainIncidence {P : Type v} [CommGroup P] {M : Type t}
    (c : P →* Multiplicative ℤ) (r : P → M) (z : Multiplicative ℤ → M) (τ : M ≃ M) : Prop :=
  let u := Multiplicative.ofAdd (1 : ℤ)
  ∀ g h, τ (r g) = r h → ∀ i, i = c g ∨ i = c g * u →
    τ (z i) = z (c h) ∨ τ (z i) = z (c h * u)

/-- The three cases of Ngô 8.1.15 on geometric points, including the
fixed regular point specialization used in Proposition 8.3.8. -/
def ChainCountStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (P : Type v) [CommGroup P]
    (M : Type t) [MulAction P M] (σ : P ≃* P) (τ : M ≃ M)
    (he : ∀ p m, τ (p • m) = σ p • τ m)
    (c : P →* Multiplicative ℤ) (split : Bool) (_ : TorusCoordinate k c σ split),
    (∀ p, c (σ p) = if split then c p else (c p)⁻¹) →
    ∀ (r : P → M) (z : Multiplicative ℤ → M), TwoOrbits c r z →
    PreservesChainIncidence c r z τ →
    ∀ s : P, τ (r 1) = r s →
    (∃ n : ℕ, 0 < n ∧ (τ : M → M)^[n] (r 1) = r 1) →
    let u := Multiplicative.ofAdd (1 : ℤ)
    let i := (c s).toAdd
    (split = true → i = 0) ∧
    τ (z 1) = z (if split then c s else c s * u) ∧
    ((∃ g, τ (r g) = r g) ↔ i % 2 = 0) ∧
    (split = false → ((∃ j, τ (z j) = z j) ↔ i % 2 ≠ 0)) ∧
    ∃ h : IsFinite (TwistedGroupoid σ τ he),
      ∀ (K : Type w) [Field K] [CharZero K] (χ : Multiplicative ℤ →* Kˣ)
        (hχ : ∀ p, χ (c (σ p)) = χ (c p)), (split = false → χ u ≠ 1) →
        let mass := (Nat.card (FixedKernel c σ) : K) *
          weightedCard h (twistWeight σ τ he (χ.comp c) hχ)
        mass = (if i % 2 = 0 then (Nat.card k : K) else -(Nat.card k : K)) ∧
        ((∃ g, τ (r g) = r g) → mass = (Nat.card k : K))

end Langlands.Ngo.Counting
