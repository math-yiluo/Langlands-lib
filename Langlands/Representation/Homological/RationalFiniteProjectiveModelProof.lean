import Langlands.Representation.Homological.RationalFiniteProjectiveModelReduction
import Langlands.Representation.Homological.RationalProjectiveDimensionProof
import Langlands.Representation.Homological.FiniteProjectiveModelProof

universe u v

namespace Langlands.SmoothRep

/-- Finite-length smooth representations of the rational group and of its dynamic Levis
admit bounded resolutions by finitely generated projectives in the ambient smooth category. -/
theorem rationalFiniteProjectiveModel : RationalFiniteProjectiveModelStatement.{u, v} :=
  rationalFiniteProjectiveModel_of_dimension
    rationalProjectiveDimensionStatement finiteProjectiveModelOfDimension

end Langlands.SmoothRep
