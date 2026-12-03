import Langlands.Representation.Aubert.General.RationalContragredientAssembly
import Langlands.Representation.Aubert.General.InducedWeylClassComparison
import Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof

/-! # Contragredient commutation on the actual rational-point group -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- The rational alternating operator commutes with the smooth contragredient
on the exact finite-length Grothendieck group. -/
theorem rationalContragredientCommutation :
    RationalContragredientCommutationStatement.{u, v} :=
  rationalContragredientCommutation_of_admissibility_and_inducedWeyl
    Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible.{u, max (u + 1) v}
    Langlands.Aubert.General.dynamicLeviFiniteLengthAdmissible.{u, max (u + 1) v}
    (rationalInducedClassWeylConjugacy_of_inducedK0WeylConjugacy
      rationalInducedK0WeylConjugacy.{u, v})

end Langlands.Aubert.General.RationalPointFamily
