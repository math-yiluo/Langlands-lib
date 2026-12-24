import Langlands.Endoscopy.LocalDuality.TorusPointsStructureStatement
import Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement

/-! # The structure of maximal tori on `K`-points from the geometric statements -/

namespace Langlands.Endoscopy.LocalDuality

open GroupScheme

universe u

/-- `TorusPointsStructureStatement` follows from four statements about a smooth affine group
over an algebraically closed field, applied to the base change of `G` to `K`: conjugacy of
maximal tori, the Cartan decomposition and finiteness of the Weyl group on rational points, and
divisibility of the rational points of a torus. -/
def TorusPointsStructureSplitStatement : Prop :=
  MaximalTorusPointsConjugacyStatement.{u} → CartanPointsDecompositionStatement.{u} →
    TorusWeylPointsFiniteStatement.{u} → TorusRationalPointsDivisibleStatement.{u} →
      TorusPointsStructureStatement.{u}

end Langlands.Endoscopy.LocalDuality
