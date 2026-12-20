import Langlands.Ngo.Counting.TwistedPoint

/-! # Twisted counts for a free orbit and a quotient orbit -/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v w t

/-- A regular orbit parametrized by the group and another parametrized by a quotient. -/
structure TwoOrbits {P : Type u} [CommGroup P] {M : Type v} [MulAction P M]
    {B : Type t} [CommGroup B] (c : P →* B) (r : P → M) (z : B → M) : Prop where
  onto : Function.Surjective c
  partition : Function.Bijective (Sum.elim r z)
  regular : ∀ p g, p • r g = r (p * g)
  quotient : ∀ p i, p • z i = z (c p * i)

/-- The two classes, their twists and automorphism orders, and the resulting
mass for any invariant weight in the two-orbit calculation of Ngô 8.1.15. -/
def TwoOrbitMassStatement : Prop :=
  ∀ (P : Type u) [CommGroup P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ p m, τ (p • m) = σ p • τ m)
    (B : Type t) [CommGroup B] (c : P →* B) (r : P → M) (z : B → M),
    TwoOrbits c r z →
    (∀ p, c p = 1 → ∃ a, c a = 1 ∧ a * (σ a)⁻¹ = p) → Finite (FixedKernel c σ) →
    ∀ (s : P) (d : B), τ (r 1) = r s → τ (z 1) = z d →
    ∃ (h : IsFinite (TwistedGroupoid σ τ he)) (x y : TwistedGroupoid σ τ he),
      x.back.point = r 1 ∧ x.back.twist = s⁻¹ ∧
      y.back.point = z 1 ∧ c y.back.twist = d⁻¹ ∧
      IsEmpty (x ⟶ y) ∧
      (∀ w : TwistedGroupoid σ τ he, Nonempty (x ≅ w) ∨ Nonempty (y ≅ w)) ∧
      Nat.card (x ⟶ x) = 1 ∧ Nat.card (y ⟶ y) = Nat.card (FixedKernel c σ) ∧
      ∀ (K : Type w) [Field K] [CharZero K] (a : Weight (TwistedGroupoid σ τ he) K),
        weightedCard h a = a.val x + a.val y / (Nat.card (FixedKernel c σ) : K)

end Langlands.Ngo.Counting
