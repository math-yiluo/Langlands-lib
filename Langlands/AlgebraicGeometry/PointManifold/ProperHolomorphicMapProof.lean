import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionZariskiClosed
import Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapReduction

namespace Langlands.AlgebraicGeometry.PointManifold

/-- Every holomorphic map between the complex points of smooth proper complex schemes
is induced by a morphism over `Spec ℂ`. -/
theorem properHolomorphicMapAlgebraicity : ProperHolomorphicMapAlgebraicityStatement :=
  properHolomorphicMapAlgebraicity_of_compactImmersion compactImmersionZariskiClosed

end Langlands.AlgebraicGeometry.PointManifold
