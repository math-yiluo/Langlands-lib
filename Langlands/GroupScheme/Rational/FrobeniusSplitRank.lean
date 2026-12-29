import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.GaloisPointDescent

/-! # Split rank from a Frobenius-equivariant quotient of geometric points -/

noncomputable section

universe u r

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- A subgroup of geometric points over a finite field that maps onto a product of
multiplicative groups with p-primary kernel and the split Frobenius action gives a
lower bound for the split rank. -/
def FrobeniusSplitRankStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (σ : K ≃ₐ[k] K), (∀ a : K, σ a = a ^ Nat.card k) →
    ∀ {Ω : Type r} [Field Ω] [IsAlgClosed Ω], ringChar Ω = ringChar k →
    ∀ {I : Type r} [Finite I] (H : Subgroup (Lie.AffinePoints G K)) (π : H →* (I → Ωˣ)),
      Function.Surjective π →
      (∀ x : H, π x = 1 → ∃ n : ℕ, x ^ (ringChar k ^ n) = 1) →
      (∀ x : H, ∃ y : H, y.val = GaloisPoint.conjugate k K G σ x.val ∧
        π y = π x ^ Nat.card k) →
      (Nat.card I : ℕ∞) ≤ splitRank G

end Langlands.GroupScheme
