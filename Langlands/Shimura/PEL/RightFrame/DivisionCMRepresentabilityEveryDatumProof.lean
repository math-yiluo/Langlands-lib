import Langlands.Shimura.PEL.HarrisTaylorCMDivisionRepresentabilityProof
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityAssemblyStatement

/-! # Division-case CM representability on every datum -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- Apply division-case CM representability to an arbitrary datum and its geometric
prerequisites. -/
theorem divisionCMRepresentabilityEveryDatum :
    DivisionCMRepresentabilityEveryDatumStatement := by
  intro E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor
  exact divisionCMRepresentability D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
