import Langlands.Representation.Hecke.RenardIwahoriHeckeSubalgebraFinitenessStatement

/-! # Failure of the unrestricted Hecke subalgebra lemma of Renard V.5.3 -/

namespace Langlands.Hecke

/-- The assertion about the generated subalgebra fails already for fields in `Type 0`,
with the dominant generators of `A` and the chamber compatibility of V.3.23. -/
def RenardIwahoriHeckeSubalgebraRefutationStatement : Prop :=
  ¬ RenardIwahoriHeckeSubalgebraFinitenessStatement.{0}

end Langlands.Hecke
