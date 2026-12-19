import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The centralizer of a maximal torus of the neutral fixed group

Steinberg's theorem on semisimple automorphisms, in the form of Kottwitz and Shelstad,
*Foundations of twisted endoscopy*, Theorem 1.1.A(3)–(4): for an automorphism `α` of finite
order of a connected reductive group `G` over a field of characteristic zero, the centralizer in
`G` of a maximal torus of the neutral component of the fixed points of `α` is a maximal torus
of `G`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- **The centralizer of a maximal torus of the fixed group is a maximal torus** (Steinberg;
Kottwitz–Shelstad, Theorem 1.1.A). Let `K` be a field of characteristic zero, `G` a connected
reductive group over `K`, `α` an automorphism of `G` of finite order, and `i : D ⟶ G` the
neutral component of the fixed points of `α`. For every maximal torus `s : S ⟶ D` of `D`, the
centralizer of `S` in `G` is represented by a maximal torus of `G`. -/
def FixedTorusCentralizerStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (G : GroupScheme (Spec (CommRingCat.of K))),
    IsConnectedReductive G →
    ∀ (α : Aut G) (m : ℕ), 0 < m → α ^ m = 1 →
    ∀ (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ G), IsConnectedFixed α i →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of K))) (s : S.toGrp ⟶ D), IsMaximalTorus s →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ (torusCentralizer (s ≫ i)).IsRepresentedBy t

end Langlands.Endoscopy.Weighted
