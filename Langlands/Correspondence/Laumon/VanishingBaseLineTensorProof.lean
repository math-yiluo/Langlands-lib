import Langlands.Correspondence.Laumon.VanishingBaseLineReduction
import Langlands.Correspondence.Laumon.VanishingBaseLineSystemProof
import Langlands.Correspondence.Laumon.UnramifiedStrictLineProof

/-!
# Twists of vanishing cycles by lines from the base

Proof of `VanishingBaseLineTensorStatement` (SGA 7 XIII (2.1.1)–(2.1.2); Laumon (1987), (2.5.2);
Henniart (1988), §4.3): the implication `vanishingBaseLineTensorReduction` of
`Langlands.Correspondence.Laumon.VanishingBaseLineReduction` applied to the system of twists of
vanishing cycles (`vanishingBaseLineSystem`) and to the unramified line on the strict charts
(`unramifiedStrictLine`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Vanishing cycles commute with twists by lines from the base field** (SGA 7 XIII
(2.1.1)–(2.1.2), Laumon (2.5.2), Henniart §4.3): `VanishingBaseLineTensorStatement`, from
`vanishingBaseLineTensorReduction` with `vanishingBaseLineSystem` and `unramifiedStrictLine`. -/
theorem vanishingBaseLineTensor : VanishingBaseLineTensorStatement.{u} :=
  vanishingBaseLineTensorReduction vanishingBaseLineSystem unramifiedStrictLine

end Langlands.Henniart.Laumon
