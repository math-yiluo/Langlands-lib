import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Rational.Characters

/-! # Generic central perturbation along a cocharacter -/

open CategoryTheory AlgebraicGeometry Filter Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

/-- Outside finitely many parameters the full centralizer of a shifted
point is the centralizer of the original point inside the cocharacter Levi.
The equality is one of subgroup functors on all test schemes. -/
def GenericLeviCentralizerStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (x : rationalPoints G),
    x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) →
    ∀ᶠ t : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp in cofinite,
      G.pointCentralizer (rationalPoints.map χ t * x) =
        Dynamic.centralizer χ ⊓ G.pointCentralizer x

end Langlands.Stabilization.Ordinary.Local
