import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Torus.Weights

/-! # Roots trivial at a point and the centralizer tangent space -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison
set_option autoImplicit false
universe u

/-- The characters occurring as roots which take the value one at `t`. -/
def centralizingRoots {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (t : rationalPoints T.toGrp) : Set (characterLattice T) :=
  {χ | χ ∈ roots i ∧ Lie.characterValue χ (rationalCoeffEquiv k T.toGrp t) = 1}

/-- Equality of the two root tests is equivalent to equality of the actual
tangent submodules of the scheme-theoretic point centralizers. -/
def RootFixedSpaceStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))), IsSplitTorus T.toGrp →
    ∀ (i : T.toGrp ⟶ G) (t s : rationalPoints T.toGrp),
      centralizingRoots i t = centralizingRoots i s ↔
      (G.pointCentralizer (rationalPoints.map i t)).lie k =
        (G.pointCentralizer (rationalPoints.map i s)).lie k

end Langlands.Stabilization.Singular
