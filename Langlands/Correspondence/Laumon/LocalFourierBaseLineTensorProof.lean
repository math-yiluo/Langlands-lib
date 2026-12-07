import Langlands.Correspondence.Laumon.VanishingBaseLineReduction
import Langlands.Correspondence.Laumon.VanishingBaseLineSystemProof
import Langlands.Correspondence.Laumon.UnramifiedStrictLineProof
import Langlands.Correspondence.Laumon.LocalFourierKernelBaseLineProof

/-!
# Twists of the local Fourier transforms by unramified lines

Proof of `LocalFourierBaseLineTensorStatement` (Laumon (1987), (2.5.2); Henniart (1988), §4.3):
the implication `localFourierBaseLineTensorReduction` of
`Langlands.Correspondence.Laumon.VanishingBaseLineReduction` applied to the system of twists of
vanishing cycles (`vanishingBaseLineSystem`), to the unramified line on the strict charts
(`unramifiedStrictLine`) and to the projection formula of the local kernels
(`localFourierKernelBaseLine`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The local Fourier transforms commute with twists by unramified lines** (Laumon (2.5.2),
Henniart §4.3): `LocalFourierBaseLineTensorStatement`, from
`localFourierBaseLineTensorReduction` with `vanishingBaseLineSystem`, `unramifiedStrictLine` and
`localFourierKernelBaseLine`. -/
theorem localFourierBaseLineTensor : LocalFourierBaseLineTensorStatement.{u} :=
  localFourierBaseLineTensorReduction vanishingBaseLineSystem unramifiedStrictLine
    localFourierKernelBaseLine

end Langlands.Henniart.Laumon
