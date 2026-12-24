import Langlands.Endoscopy.LocalDuality.TorusPointsStructureSplit
import Langlands.GroupScheme.Absolute.MaximalTorusPointsConjugacy
import Langlands.GroupScheme.Absolute.CartanPointsDecomposition
import Langlands.GroupScheme.Absolute.TorusWeylPointsFinite
import Langlands.GroupScheme.Absolute.TorusRationalPointsDivisible

/-! # Structure of maximal tori on points over a separable closure -/

namespace Langlands.Endoscopy.LocalDuality
open GroupScheme

universe u

/-- Maximal torus structure on coefficient points in characteristic zero. -/
theorem torusPointsStructure : TorusPointsStructureStatement.{u} :=
  torusPointsStructureSplit maximalTorusPointsConjugacy cartanPointsDecomposition
    torusWeylPointsFinite torusRationalPointsDivisible

end Langlands.Endoscopy.LocalDuality
