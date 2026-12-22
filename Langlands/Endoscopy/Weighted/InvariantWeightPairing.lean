import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # An invariant form pairing opposite cocharacter weight spaces -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Invariant pairing of opposite weight spaces.** Let `k` be a field and `G` a connected
reductive group over `k` of absolute rank at most `N` with `WaldspurgerGood N (ringChar k)`.
Then `Lie(G)` has a symmetric bilinear form `B` with `B ⁅x, a⁆ b = -B a ⁅x, b⁆` such that for
every cocharacter `ν : 𝔾_m ⟶ G` over `k` and every integer `w ≠ 0`, a vector of `ν`-weight `w`
that is `B`-orthogonal to the `ν`-weight space of weight `-w` is zero. -/
def InvariantWeightPairingStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∃ B : LinearMap.BilinForm k (Additive (lieKernel G k)),
      (∀ a b, B a b = B b a) ∧
      (∀ x a b : Additive (lieKernel G k), B ⁅x, a⁆ b = -B a ⁅x, b⁆) ∧
      ∀ (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (w : ℤ), w ≠ 0 →
        ∀ a ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) w),
          (∀ b ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (-w)), B a b = 0) →
            a = 0

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
