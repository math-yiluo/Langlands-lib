import Langlands.Correspondence.Laumon.KatzGabberRetraction
import Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction
import Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof
import Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof

/-!
# The Katz–Gabber retraction theorem

Katz (1986), Corollaries (1.4.7)–(1.4.11), pp. 81–83, and Laumon (1987), Théorème (2.2.2.2),
p. 157. This module proves `KatzGabberRetractionStatement` (`katzGabberRetraction`): for a finite
field `k` and an end `e`, the local monodromy map is injective modulo the kernel of the tame
quotient at the opposite end, there is a unique Katz–Gabber retraction, its kernel is the kernel
of the special quotient, and its restriction to the geometric fundamental group is the unique
continuous homomorphism into the inertia group that is trivial on that tame kernel and retracts
the local monodromy map on inertia.

The proof composes three results of the Library:

* `katzGabberRetractionStatement_of_specialCoverEquivalence`
  (`Langlands.Correspondence.Laumon.KatzGabberRetraction`): Katz's special-cover equivalence
  `SpecialCoverEquivalenceStatement` implies `KatzGabberRetractionStatement`;
* `specialCoverEquivalence_of_cofinality_of_galoisLift`
  (`Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction`): the special-cover
  equivalence follows from `GeometricTameKummerCofinalityStatement` and
  `LaurentKummerGaloisLiftStatement`;
* `geometricTameKummerCofinality` and `laurentKummerGaloisLift`
  (`Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof`,
  `Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof`), which prove these two inputs.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The Katz–Gabber retraction theorem** (Laumon 1987, Théorème (2.2.2.2), p. 157; Katz 1986,
Corollaries (1.4.9)–(1.4.11), pp. 82–83): proof of `KatzGabberRetractionStatement`. Katz's
special-cover equivalence, obtained from the geometric cofinality of the Kummer covers and the
lifting of automorphisms along Kummer and constant extensions of the end field, gives the
retraction theorem by `katzGabberRetractionStatement_of_specialCoverEquivalence`. -/
theorem katzGabberRetraction : KatzGabberRetractionStatement.{u} :=
  katzGabberRetractionStatement_of_specialCoverEquivalence
    (specialCoverEquivalence_of_cofinality_of_galoisLift geometricTameKummerCofinality
      laurentKummerGaloisLift)

end Langlands.Henniart.Laumon
