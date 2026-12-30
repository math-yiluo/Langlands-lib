import Langlands.Ngo.Counting.TorusKernel
import Mathlib.GroupTheory.Index

/-! # The neutral subgroup index on the simple resultant locus -/

open Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v t l w

/-- Descent of an integral subgroup quotient to the fixed points of a
one-dimensional torus, as needed for the volume formula in Ngô §8.5.9. -/
def NeutralTorusIndexStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : Type v) [CommGroup G]
    (H : Type t) [CommGroup H] (P : Type l) [CommGroup P] (B : Type w) [CommGroup B]
    (ι : G →* H) (σ : H ≃* H) (τ : P ≃* P) (φ : H →* P) (c : P →* B)
    (split : Bool) (_ : TorusCoordinate k c τ split)
    (T' : Subgroup H),
    (∀ h, σ h = h ↔ h ∈ ι.range) →
    (∀ h, φ (σ h) = τ (φ h)) →
    φ.ker ≤ T' → T'.map φ = c.ker →
    (∀ a ∈ φ.ker, ∃ b ∈ φ.ker, a * σ b = b) →
    let S := φ.ker.comap ι
    let T := T'.comap ι
    S ≤ T ∧
    (∀ y, y ∈ T.map (φ.comp ι) ↔ c y = 1 ∧ τ y = y) ∧
    S.relIndex T = Nat.card (FixedKernel c τ) ∧
    S.relIndex T = (if split then Nat.card k - 1 else Nat.card k + 1) ∧
    ∀ Z : Subgroup G, Z ≤ S →
      Z.relIndex T = Z.relIndex S * (if split then Nat.card k - 1 else Nat.card k + 1)

end Langlands.Ngo.Counting
