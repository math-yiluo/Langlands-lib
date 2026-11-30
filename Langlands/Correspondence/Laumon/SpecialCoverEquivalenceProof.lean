import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction
import Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof
import Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof

/-!
# Special covers and covers of the punctured henselian end

For a finite field `k` and an end `e : FourierEnd` (`0` or `∞` on the line, or `0′` or `∞′` on
its dual), pullback along `puncturedEndToGm k e` is fully faithful on the special covers of `𝔾_m`
relative to `e`, and every finite étale cover of the punctured henselian end trait is isomorphic
to the pullback of a special cover (Katz 1986, Main
Theorem (1.4.1), p. 76, in the henselian form of Laumon 1987, (2.2.2), p. 156). This module proves
`SpecialCoverEquivalenceStatement` by applying the reduction
`specialCoverEquivalence_of_cofinality_of_galoisLift` to the geometric cofinality of the Kummer
covers (`geometricTameKummerCofinality`) and to the lifting of automorphisms along a Kummer and
constant extension of the end field (`laurentKummerGaloisLift`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Special covers and covers of the punctured henselian end** (Katz 1986, Main Theorem (1.4.1),
p. 76, in the henselian form of Laumon 1987, (2.2.2), p. 156). For every finite field `k` and
every end `e`, pullback along `puncturedEndToGm k e` is bijective on morphisms between special
covers relative to `e`, and every finite étale cover of the punctured end trait is isomorphic to
the pullback of a special cover relative to `e`. -/
theorem specialCoverEquivalence : SpecialCoverEquivalenceStatement.{u} :=
  specialCoverEquivalence_of_cofinality_of_galoisLift geometricTameKummerCofinality
    laurentKummerGaloisLift

end Langlands.Henniart.Laumon
