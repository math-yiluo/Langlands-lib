import Langlands.Ngo.Counting.TwoOrbitMass
import Langlands.Ngo.Counting.TorusKernel

/-! # The weighted count with one pair of roots of valuation one -/

open Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t l w

/-- Geometric point coordinates as in Ngô, 8.3.4–8.3.7. The element `a`
represents the negative coroot. The last condition uses a fixed regular
point and the unordered pair of nodes incident to its orbit. -/
structure RootLineChart (k : Type u) [Field k] [Finite k]
    {P : Type v} [CommGroup P] {M : Type t} [MulAction P M] {B : Type l} [CommGroup B]
    (c : P →* B) (σ : P ≃* P) (τ : M ≃ M) (split : Bool) (a : B)
    extends TorusCoordinate k c σ split where
  lift : B →* P
  proj : ∀ i, c (lift i) = i
  point : (B × AlgebraicClosure k) ≃ M
  shift : ∀ i j x, lift i • point (j, x) = point (i * j, x)
  scale : ∀ t j x, incl t • point (j, x) = point (j, t.val * x)
  distinct : a ≠ a⁻¹
  sign : c (σ (lift a)) = if split then a else a⁻¹
  fixed : ∃ b x, x ≠ 0 ∧ τ (point (b, x)) = point (b, x) ∧
    ∀ i, i = b ∨ i = a * b → τ (point (i, 0)) = point (b, 0) ∨
      τ (point (i, 0)) = point (a * b, 0)

/-- The calculation of Ngô, Proposition 8.3.8, over the residue field of
the place, given the root subgroup coordinates on geometric points. -/
def RootLineCountStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (P : Type v) [CommGroup P]
    (M : Type t) [MulAction P M] (B : Type l) [CommGroup B]
    (c : P →* B) (σ : P ≃* P) (τ : M ≃ M) (he : ∀ p m, τ (p • m) = σ p • τ m)
    (split : Bool) (a : B) (D : RootLineChart k c σ τ split a),
    ∃ h : IsFinite (TwistedGroupoid σ τ he),
      Nat.card (FixedKernel c σ) = (if split then Nat.card k - 1 else Nat.card k + 1) ∧
      ∀ (K : Type w) [Field K] [CharZero K] (χ : P →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
        (split = false → χ (D.lift a) ≠ 1) →
        (Nat.card (FixedKernel c σ) : K) * weightedCard h (twistWeight σ τ he χ hχ) =
          (Nat.card k : K)

end Langlands.Ngo.Counting
