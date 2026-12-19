import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.RelativeLevi.Basic
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The connected fixed group of a stable Levi subgroup is a split-torus centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- Let `α` be an automorphism of a connected reductive group `G` over a field `k`, of finite
order `n` invertible in `k`, preserving a parabolic subgroup `P` of `G` and a Levi subgroup `L`
of `P`. Write `i : D ⟶ G` and `iL : DL ⟶ L` for the neutral components of the fixed groups of
`α` and of its restriction `αL` to `L`, and `f : DL ⟶ D` for the induced map. Then `DL` is the
centralizer in `D` of a split subtorus of `D` (Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.3, p. 142). -/
def FixedLeviCentralizerStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))),
    IsConnectedReductive G →
    ∀ (α : Aut G) (n : ℕ), 0 < n → IsUnit (n : k) → α ^ n = 1 →
    ∀ (P L : GroupScheme (Spec (CommRingCat.of k))) (p : P ⟶ G) (l : L ⟶ P),
      IsRelativeParabolicSubgroup p → IsRelativeLeviSubgroup l →
    ∀ (αP : P ≅ P) (αL : Aut L),
      p ≫ α.asIso.hom = αP.hom ≫ p → l ≫ αP.hom = αL.asIso.hom ≫ l →
    ∀ (D DL : GroupScheme (Spec (CommRingCat.of k))) (i : D ⟶ G) (iL : DL ⟶ L),
      IsConnectedFixed α i → IsConnectedFixed αL iL →
    ∀ f : DL ⟶ D, f ≫ i = iL ≫ l ≫ p →
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of k))) (a : A.toGrp ⟶ D),
      IsSplitSubtorus a ∧ (torusCentralizer a).IsRepresentedBy f

end Langlands.Endoscopy.Weighted
