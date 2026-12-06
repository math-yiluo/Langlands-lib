import Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneReduction
import Langlands.Covering.KazhdanPatterson.KPOppositeGenericIntertwinerProof
import Langlands.Covering.KazhdanPatterson.KPOppositeHeckeSpecializationProof

/-!
# The opposite quotient and the standard subrepresentation

The generic intertwiner and Hecke specialization theorems supply the inputs to
the multiplicity-one comparison.
-/

namespace Langlands.KazhdanPatterson

universe u

/-- Under Jacquet multiplicity one for both inductions, each irreducible
genuine quotient of the opposite induction is isomorphic to each irreducible
genuine subrepresentation of the standard induction. -/
theorem kpOppositeQuotientSubrepresentation :
    KPOppositeQuotientSubrepresentationStatement.{u} :=
  kpOppositeQuotientSubrepresentation_of_inputs
    kpOppositeGenericIntertwiner kpOppositeHeckeSpecialization

end Langlands.KazhdanPatterson
