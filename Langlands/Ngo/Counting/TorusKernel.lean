import Langlands.Ngo.Counting.TwistedPoint
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Rational order and Lang map for a one-dimensional torus kernel -/

namespace Langlands.Ngo.Counting

universe u v t

/-- A coordinate on a geometric kernel with the Frobenius action of a
one-dimensional torus. The Boolean records whether the torus is split. -/
structure TorusCoordinate (k : Type u) [Field k] [Finite k]
    {P : Type v} [CommGroup P] {B : Type t} [CommGroup B]
    (c : P →* B) (σ : P ≃* P) (split : Bool) where
  incl : (AlgebraicClosure k)ˣ →* P
  injective : Function.Injective incl
  range_eq : incl.range = c.ker
  frobenius : ∀ t, σ (incl (t ^ Nat.card k)) = incl (if split then t else t⁻¹)

/-- Lang surjectivity and the order of the rational kernel, for either
action on the cocharacter lattice in Ngô 8.1.15. -/
def TorusKernelStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (P : Type v) [CommGroup P] (B : Type t) [CommGroup B]
    (c : P →* B) (σ : P ≃* P) (split : Bool) (_ : TorusCoordinate k c σ split),
    (∀ p, c p = 1 → ∃ a, c a = 1 ∧ a * (σ a)⁻¹ = p) ∧
    Finite (FixedKernel c σ) ∧
    Nat.card (FixedKernel c σ) = if split then Nat.card k - 1 else Nat.card k + 1

end Langlands.Ngo.Counting
