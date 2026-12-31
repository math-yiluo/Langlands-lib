import Langlands.GroupScheme.Torus.Maximal
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.GroupScheme.Rational.Characters
import Mathlib.Analysis.Normed.Field.Basic

/-! # Torus coordinates of conjugates near the identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
open Langlands.AlgebraicGeometry.PointTopology
universe u

/-- A point of a fixed torus lies near the identity as soon as some conjugate
lies sufficiently near the identity in the ambient group. -/
def TorusConjugateLimitStatement : Prop :=
  ∀ {k : Type u} [NormedField k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine T.toGrp.X.left]
    (i : T.toGrp ⟶ G), IsTorus T.toGrp → IsClosedSubgroup i →
    let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology k T.toGrp.X
    let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
    ∀ U ∈ 𝓝 (1 : rationalPoints T.toGrp), ∀ᶠ z in 𝓝 (1 : rationalPoints G),
      ∀ t x, x⁻¹ * rationalPoints.map i t * x = z → t ∈ U

end Langlands.Endoscopy.MW
