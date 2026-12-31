import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Presenting a parabolic and Levi by a cocharacter of a specified torus -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The torus factors through the Levi. Its indicated cocharacter cuts out the
parabolic and the Levi as subgroup functors of the ambient group. -/
def PresentsTorusLevi {S : Scheme.{u}} {G P M : GroupScheme S} {T : CommGroupScheme S}
    (ν : (Gm S).toGrp ⟶ T.toGrp) (i : T.toGrp ⟶ G) (p : P ⟶ G) (m : M ⟶ P)
    (t : T.toGrp ⟶ M) : Prop :=
  t ≫ m ≫ p = i ∧ (Dynamic.parabolic (ν ≫ i)).IsRepresentedBy p ∧
    (Dynamic.centralizer (ν ≫ i)).IsRepresentedBy (m ≫ p)

/-- A single rational cocharacter of the specified maximal torus recovers a given
parabolic and Levi and defines such a pair for every other maximal embedding. -/
def TorusLeviPresentationStatement : Prop :=
  ∀ (F : Type u) [Field F] (G P M : GroupScheme (Spec (CommRingCat.of F)))
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (p : P ⟶ G) (m : M ⟶ P) (t : T.toGrp ⟶ M),
    IsConnectedReductive G → IsMaximalTorus i → IsParabolicSubgroup p →
    IsRationalLeviSubgroup m → t ≫ m ≫ p = i →
    ∃ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp,
      PresentsTorusLevi ν i p m t ∧
      ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ H),
        IsConnectedReductive H → IsMaximalTorus j →
        ∃ (Q N : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ H) (n : N ⟶ Q)
          (s : T.toGrp ⟶ N), IsParabolicSubgroup q ∧ IsRationalLeviSubgroup n ∧
            IsMaximalTorus s ∧ PresentsTorusLevi ν j q n s

end Langlands.Stabilization.Ordinary.Local
