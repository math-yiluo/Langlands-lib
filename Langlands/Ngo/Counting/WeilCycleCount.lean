import Langlands.Ngo.Counting.RootLineCount
import Langlands.Endoscopy.Weighted.CyclicTwists
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! # Weighted mass on a cycle of Frobenius factors -/

noncomputable section
open Langlands.GroupoidCardinality Langlands.Endoscopy.Weighted.CyclicTwists

namespace Langlands.Ngo.Counting

universe u v t l w

/-- A component projection applied at every geometric place. -/
def cycleProjection (n : ℕ) {P : Type v} [CommGroup P] {B : Type l} [CommGroup B]
    (c : P →* B) : (Fin (n+1) → P) →* (Fin (n+1) → B) where
  toFun x i := c (x i)
  map_one' := funext fun _ => map_one c
  map_mul' x y := funext fun i => map_mul c (x i) (y i)

/-- Restriction of scalars on weighted twisted counts in geometric coordinates,
including the simple resultant factor of Ngô 8.3.8. -/
def WeilCycleCountStatement : Prop :=
  ∀ (n : ℕ) (P : Type v) [CommGroup P] (M : Type t) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ p m, τ (p • m) = σ p • τ m)
    (B : Type l) [CommGroup B] (c : P →* B)
    (K : Type w) [Field K] [CharZero K] (ψ : (Fin (n+1) → P) →* Kˣ)
    (hψ : ∀ p, ψ (groupShift n σ p) = ψ p),
    let s := groupShift n σ
    let f := shift n τ
    let e := compatible n σ τ he
    let C := cycleProjection n c
    Nat.card (FixedKernel C s) = Nat.card (FixedKernel c σ) ∧
    (IsFinite (TwistedGroupoid s f e) ↔ IsFinite (TwistedGroupoid σ τ he)) ∧
    ∃ (χ : P →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
      (∀ p, χ p = ψ (Pi.mulSingle 0 p)) ∧
      (∀ x, ψ x = ∏ i, χ (x i)) ∧
      (∀ (h : IsFinite (TwistedGroupoid s f e)) (h' : IsFinite (TwistedGroupoid σ τ he)),
        weightedCard h (twistWeight s f e ψ hψ) =
          weightedCard h' (twistWeight σ τ he χ hχ)) ∧
      ∀ (k E : Type u) [Field k] [Finite k] [Field E] [Finite E] [Algebra k E],
        Module.finrank k E = n + 1 →
        ∀ (split : Bool) (a : B) (D : RootLineChart E c σ τ split a),
        (split = false → ψ (Pi.mulSingle 0 (D.lift a)) ≠ 1) →
        ∃ h : IsFinite (TwistedGroupoid s f e),
          (Nat.card (FixedKernel C s) : K) * weightedCard h (twistWeight s f e ψ hψ) =
            (Nat.card k : K) ^ (n + 1)

end Langlands.Ngo.Counting
