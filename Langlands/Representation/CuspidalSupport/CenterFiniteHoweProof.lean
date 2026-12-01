import Langlands.Representation.CuspidalSupport.CenterFiniteHoweReduction
import Langlands.Representation.CuspidalSupport.FiniteTypeComponentCharacterizationReduction
import Langlands.Representation.CuspidalSupport.FiniteTypeCenterAdmissibleReduction
import Langlands.Representation.CuspidalSupport.BernsteinCentralProjectorReduction
import Langlands.Representation.CuspidalSupport.BernsteinInducedProgeneratorProof
import Langlands.Representation.CuspidalSupport.BernsteinDecompositionStatementsFromInputs
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof
import Langlands.Representation.Smooth.Admissibility.HoweProof

/-! # Renard VI.10.8: the centre form of Howe's theorem

The theorem `centerFiniteHowe` proves `CenterFiniteHoweStatement` with no premise.
It applies `centerFiniteHowe_of_inputs` to Howe's finite-length theorem (VI.6.3),
the VI.10.7 Theorem, the VI.10.7 Proposition and the central idempotents of VI.7.4.
The last three are obtained here from the Bernstein decomposition of VI.7.2 at
carrier universe `max uF uV` and the induced progenerator theorem of VI.10.1.
-/

namespace Langlands.Aubert.General.RepresentedParabolic

open Langlands.CuspidalSupport

universe uF uV

/-- The decomposition conjunct of Renard VI.7.2 at carrier universe `max uF uV`,
assembled from represented VI.5.4, represented VI.5.2 and the two decompositions
of the cuspidal category in VI.3.5. -/
private theorem bernsteinDecomposition_max :
    BernsteinDecompositionStatement.{uF, max uF uV} :=
  bernsteinDecompositionStatement_of_inputs.{uF, max uF uV}
    leviSupercuspidalInductionAssociation.{uF, max uF uV}
    leviInductionNoSupercuspidalSubquotient.{uF, max uF uV}
    rationalCuspidalInertiaProductDecomposition.{uF, max uF uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}
    rationalWholeCuspidalCategoryDecomposition.{uF, max uF uV}

/-- **Renard VI.10.8, Theorem.** For a smooth representation of `G(F)`, any two of
the properties finite type, admissibility and `ℨ(G)`-finiteness imply the third,
and then the representation has finite length. -/
theorem centerFiniteHowe : CenterFiniteHoweStatement.{uF, uV} :=
  centerFiniteHowe_of_inputs.{uF, uV}
    SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength
    (finiteTypeCenterAdmissible_of_inputs.{uF, uV} bernsteinDecomposition_max.{uF, uV}
      bernsteinInducedProgeneratorTheorem.{uF, uV})
    (finiteTypeComponentCharacterization_of_inputs.{uF, uV}
      (finiteTypeCenterAdmissible_of_inputs.{uF, max uF uV} bernsteinDecomposition_max.{uF, uV}
        bernsteinInducedProgeneratorTheorem.{uF, max uF uV})
      bernsteinDecomposition_max.{uF, uV})
    (bernsteinCentralIdempotent_of_decomposition bernsteinDecomposition_max.{uF, uV})

end Langlands.Aubert.General.RepresentedParabolic
