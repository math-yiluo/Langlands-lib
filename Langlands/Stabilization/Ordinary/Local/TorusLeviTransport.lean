import Langlands.Stabilization.Ordinary.Local.TorusLeviPresentation
import Langlands.GroupScheme.Dynamic.BaseChange

/-! # Comparison of parabolics and Levi subgroups along matched tori -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A comparison between the two chains from a fixed torus up to an ambient isomorphism. -/
def MatchesTorusLevi {S : Scheme.{u}} {G H P M Q N : GroupScheme S} {T : CommGroupScheme S}
    (p : P ⟶ G) (m : M ⟶ P) (t : T.toGrp ⟶ M) (q : Q ⟶ H) (n : N ⟶ Q)
    (s : T.toGrp ⟶ N) (e : G ≅ H) (w : (P ≅ Q) × (M ≅ N)) : Prop :=
  w.1.hom ≫ q = p ≫ e.hom ∧ w.2.hom ≫ n = m ≫ w.1.hom ∧ t ≫ w.2.hom = s

/-- Base change preserves the presentation. For two presentations by the same
cocharacter, matching the torus is equivalent to uniquely matching the full chains. -/
def TorusLeviTransportStatement : Prop :=
  ∀ (S : Scheme.{u}) (G P M : GroupScheme S) (T : CommGroupScheme S)
    (ν : (Gm S).toGrp ⟶ T.toGrp) (i : T.toGrp ⟶ G) (p : P ⟶ G) (m : M ⟶ P)
    (t : T.toGrp ⟶ M), PresentsTorusLevi ν i p m t →
    (∀ (S' : Scheme.{u}) (b : S' ⟶ S),
      let B := GroupScheme.baseChange b
      PresentsTorusLevi (T := (CommGroupScheme.baseChange b).obj T)
        (Dynamic.baseChangeCocharacter b ν) (B.map i) (B.map p) (B.map m) (B.map t)) ∧
    ∀ (H Q N : GroupScheme S) (j : T.toGrp ⟶ H) (q : Q ⟶ H) (n : N ⟶ Q)
      (s : T.toGrp ⟶ N), PresentsTorusLevi ν j q n s →
      ∀ e : G ≅ H, i ≫ e.hom = j ↔ ∃! w, MatchesTorusLevi p m t q n s e w

end Langlands.Stabilization.Ordinary.Local
