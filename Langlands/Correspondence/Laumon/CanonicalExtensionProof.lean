import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CanonicalExtensionReduction
import Langlands.Correspondence.Laumon.GmBaseChangeSpecial
import Langlands.Correspondence.Laumon.KatzGabberRetraction
import Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction
import Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof
import Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof

/-!
# The monodromy and functorial properties of the canonical extension

This module proves `CanonicalExtensionMonodromyStatement` (Laumon 1987, Théorème (2.2.2.2) and
the paragraph after it, p. 157; Katz 1986, Theorem (1.5.6) and Corollary (1.5.7), pp. 85–86) as
`canonicalExtensionMonodromy`, by composing results of the Library:

* Katz's special-cover equivalence (`SpecialCoverEquivalenceStatement`; Katz 1986, Main Theorem
  (1.4.1), p. 76) follows from the geometric cofinality of the tame Kummer covers
  (`geometricTameKummerCofinality`) and the lifting, along a Kummer and constant extension of
  the end field, of those automorphisms that fix the elements mapped to the extended constants
  and to the Kummer parameter (`laurentKummerGaloisLift`) by
  `specialCoverEquivalence_of_cofinality_of_galoisLift`;
* the Katz–Gabber retraction theorem (`KatzGabberRetractionStatement`; Katz 1986,
  (1.4.7)–(1.4.11), pp. 81–83) follows from it by
  `katzGabberRetractionStatement_of_specialCoverEquivalence`;
* with the preservation of speciality under finite extension of the ground field
  (`gmBaseChangeSpecial`), the retraction theorem gives the statement by
  `canonicalExtensionMonodromy_of_retraction`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The canonical extension** (Laumon 1987, Théorème (2.2.2.2) and the paragraph after it,
p. 157; Katz 1986, Theorem (1.5.6) and Corollary (1.5.7), pp. 85–86): proof of
`CanonicalExtensionMonodromyStatement`. The Katz–Gabber retraction theorem is obtained from
Katz's special-cover equivalence, itself obtained from the geometric tame Kummer cofinality and
the lifting, along Kummer and constant extensions of the end field, of the automorphisms fixing
the elements mapped to the extended constants and to the Kummer parameter; together with
the preservation of speciality under finite extension of the ground field it gives the statement
through `canonicalExtensionMonodromy_of_retraction`. -/
theorem canonicalExtensionMonodromy : CanonicalExtensionMonodromyStatement.{u} :=
  canonicalExtensionMonodromy_of_retraction
    (katzGabberRetractionStatement_of_specialCoverEquivalence
      (specialCoverEquivalence_of_cofinality_of_galoisLift geometricTameKummerCofinality
        laurentKummerGaloisLift))
    gmBaseChangeSpecial

end Langlands.Henniart.Laumon
