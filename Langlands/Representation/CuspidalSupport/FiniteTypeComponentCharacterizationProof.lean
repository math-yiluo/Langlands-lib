import Langlands.Representation.CuspidalSupport.FiniteTypeComponentCharacterizationReduction
import Langlands.Representation.CuspidalSupport.FiniteTypeCenterAdmissibleReduction
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorProof
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionStatementsFromInputs
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof

/-! # Renard VI.10.7, Proposition: finite type through the Bernstein components

The theorem `finiteTypeComponentCharacterization` proves
`FiniteTypeComponentCharacterizationStatement` with no premise. It applies
`finiteTypeComponentCharacterization_of_inputs` to the VI.10.7 Theorem and the
Bernstein decomposition of VI.7.2, both at carrier universe `max uF uV`.
-/

namespace Langlands.CuspidalSupport

open Langlands.Aubert.General

universe uF uV

/-- The decomposition conjunct of Renard VI.7.2 at carrier universe `max uF uV`,
assembled from represented VI.5.4, represented VI.5.2 and the two decompositions
of the cuspidal category in VI.3.5. -/
private theorem bernsteinDecomposition_max :
    BernsteinDecompositionStatement.{uF, max uF uV} :=
  bernsteinDecompositionStatement_of_inputs.{uF, max uF uV}
    RepresentedParabolic.leviSupercuspidalInductionAssociation.{uF, max uF uV}
    RepresentedParabolic.leviInductionNoSupercuspidalSubquotient.{uF, max uF uV}
    rationalCuspidalInertiaProductDecomposition.{uF, max uF uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}

/-- **Renard VI.10.7, Lemma and Proposition.** For a standard family of a connected
reductive group over a nonarchimedean local field, a smooth representation of
`G(F)` with carrier in `Type (max uF uV)` is finitely generated over `ℂ[G(F)]` if
and only if it is `ℨ(G)`-admissible and only finitely many inertial classes
support its irreducible subquotients. -/
theorem finiteTypeComponentCharacterization :
    FiniteTypeComponentCharacterizationStatement.{uF, uV} :=
  finiteTypeComponentCharacterization_of_inputs.{uF, uV}
    (finiteTypeCenterAdmissible_of_inputs.{uF, max uF uV} bernsteinDecomposition_max.{uF, uV}
      bernsteinInducedProgeneratorTheorem.{uF, max uF uV})
    bernsteinDecomposition_max.{uF, uV}

end Langlands.CuspidalSupport
