import Langlands.Covering.KazhdanPatterson.KPOppositeFixedDimensionProof
import Langlands.Covering.KazhdanPatterson.KPOppositeGenericIntertwinerProof
import Langlands.Covering.KazhdanPatterson.KPOppositeHeckeSpecializationProof
import Langlands.Covering.KazhdanPatterson.KPOppositeInductionComparison

/-!
# Reversal of an irreducible genuine product

The consequence of Kaplan–Lapid–Zou, Proposition 5.2(5), for irreducible products.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- If the normalized product of the given genuine factors is irreducible, the product
of the reversed family with the same central character is isomorphic to it. -/
theorem kpIrreducibleProductCommutation : KPIrreducibleProductCommutationStatement.{u} :=
  kpIrreducibleProductCommutation_of_inputs kpOppositeGenericIntertwiner
    kpOppositeHeckeSpecialization kpOppositeFixedDimension

end Langlands.KazhdanPatterson
