import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # Positive-weight bracket preimages from a nonnegative centralizer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Ambient bracket surjectivity.** Let `k` be a field and `G` a connected reductive group
over `k` of absolute rank at most `N` with `WaldspurgerGood N (ringChar k)`. Let
`ν : 𝔾_m ⟶ G` be a cocharacter over `k` and `X ∈ Lie(G)` a vector of `ν`-weight `2` such that
every vector `c` of negative `ν`-weight with `⁅c, X⁆ = 0` is zero. Then for every integer
`i ≥ 1` every `y` of `ν`-weight `i + 2` equals `⁅z, X⁆` for some `z ∈ Lie(G)`. -/
def AmbientBracketSurjectivityStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∀ (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (X : Additive (lieKernel G k)),
      X ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) 2) →
      (∀ w : ℤ, w < 0 → ∀ c ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) w),
        ⁅c, X⁆ = 0 → c = 0) →
      ∀ i : ℤ, 1 ≤ i →
        ∀ y ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (i + 2)),
          ∃ z : Additive (lieKernel G k), ⁅z, X⁆ = y

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
