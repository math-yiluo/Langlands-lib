import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingReduction
import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Algebra.CentralSimple.NumberFieldLocalGlobalEmbeddingProof
import Langlands.Algebra.CentralSimple.MaximalSubfieldConjugacyProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingClassProof

/-! # The local–global principle for unitary embeddings over number fields -/

universe u

namespace Langlands.CentralSimple

/-- Local embeddings of a field with involution at every completion of the base number field
give a global embedding into the central simple algebra with unitary involution. -/
theorem numberFieldUnitaryEmbedding : NumberFieldUnitaryEmbeddingStatement.{u} :=
  numberFieldUnitaryEmbeddingReduction.{u}
    numberFieldLandherr.{u}
    numberFieldLocalGlobalEmbedding.{u}
    maximalSubfieldConjugacy.{u}
    numberFieldUnitaryEmbeddingClass.{u}

end Langlands.CentralSimple
