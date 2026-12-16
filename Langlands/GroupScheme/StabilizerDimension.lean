import Langlands.GroupScheme.StabilizerTransport
import Mathlib.Topology.KrullDimension

/-! # Dimension of a stabilizer at a geometric point -/

universe u
open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.ActionStabilizer

/-- A stabilizer pulled back to a one-point parameter scheme has the dimension
of the fibre at its image. This applies in particular to every field-valued point. -/
def FibreDimensionStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S} [LocallyOfFiniteType G.X.hom]
    [Subsingleton T.left] (b : SchemeAction G Z) (x : T ⟶ Z) (t : T.left),
    topologicalKrullDim (fibreGroup b x).X.left =
      topologicalKrullDim ((stabProj b).left.fiber (x.left t))

end Langlands.GroupScheme.ActionStabilizer
