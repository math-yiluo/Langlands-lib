import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusReduction
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryAlmostAllEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryRegularLocalProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryLocalRootNeighborhoodProof
import Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceProof

/-! # Locally embeddable unitary tori of prescribed norm -/

universe u

namespace Langlands.CentralSimple

/-- A prescribed local unitary norm at every place is realized in a field with involution
that embeds into the given algebra with involution at every completion. -/
theorem numberFieldUnitaryNormTorus : NumberFieldUnitaryNormTorusStatement.{u} :=
  numberFieldUnitaryNormTorusReduction
    numberFieldUnitaryAlmostAllEmbedding
    numberFieldUnitaryRegularLocal
    numberFieldUnitaryLocalRootNeighborhood
    Global.conjugateReciprocalIrreduciblePlace

end Langlands.CentralSimple
