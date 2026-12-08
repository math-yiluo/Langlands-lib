import Langlands.AlgebraicGeometry.PointManifold.ClosedImmersionSubmanifoldProof
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionZariskiClosed
import Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldReduction
import Langlands.AlgebraicGeometry.PointManifold.ReducedSubmanifoldProof

/-! # Chow's theorem for compact complex submanifolds of projective space -/

namespace Langlands.AlgebraicGeometry.PointManifold

/-- An injective holomorphic immersion of a compact complex manifold into projective space
is induced by a closed immersion of a smooth proper complex scheme, via an analytic
diffeomorphism with its complex points. -/
theorem projectiveSubmanifoldAlgebraicity : ProjectiveSubmanifoldAlgebraicityStatement :=
  projectiveSubmanifoldAlgebraicity_of_premises compactImmersionZariskiClosed
    reducedSubmanifoldSmooth closedImmersionSubmanifoldDiffeomorph

end Langlands.AlgebraicGeometry.PointManifold
