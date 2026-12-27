import Langlands.Stabilization.Singular.RootFixedSpace
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.GroupScheme.Rational.PointTopology

/-! # The prime-to-residue-characteristic part and the root unit condition -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison KazhdanPatterson
  Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
universe u

/-- The root condition of Proposition 7.1 in a normed splitting field. -/
def RootUnitCondition {k : Type u} [NontriviallyNormedField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (t : rationalPoints T.toGrp) : Prop :=
  ∀ χ ∈ roots i,
    let z := Lie.characterValue χ (rationalCoeffEquiv k T.toGrp t)
    z = 1 ∨ ‖(z : k) - 1‖ = 1

/-- The tame part belongs to the same torus and has the same centralizing
roots, hence the same tangent centralizer. -/
def TameRootStatement : Prop :=
  ∀ (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k] (p : ℕ),
    p.Prime → ‖(p : k)‖ < 1 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of k))),
      IsSplitTorus T.toGrp → ∀ (i : T.toGrp ⟶ G), IsClosedSubgroup i →
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
      ∀ (t : rationalPoints T.toGrp) (s u : rationalPoints G),
        RootUnitCondition i t →
        IsTopologicalJordanDecomposition p (rationalPoints.map i t) s u →
        ∃ t' : rationalPoints T.toGrp, rationalPoints.map i t' = s ∧
          centralizingRoots i t = centralizingRoots i t' ∧
          (G.pointCentralizer (rationalPoints.map i t)).lie k = (G.pointCentralizer s).lie k

end Langlands.Stabilization.Singular
