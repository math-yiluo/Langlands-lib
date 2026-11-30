import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusProof

/-! # The unitary norm theorem over number fields -/

universe u

namespace Langlands.CentralSimple

/-- An element that is a reduced norm of a unitary point at every completion
is a reduced norm of a global unitary point. -/
theorem numberFieldUnitaryNorm : NumberFieldUnitaryNormStatement.{u} :=
  numberFieldUnitaryNormReduction.{u} numberFieldUnitaryEmbedding.{u}
    numberFieldUnitaryNormTorus.{u}

end Langlands.CentralSimple
