import Langlands.Representation.RealReductive.UnitaryCartan.StableLimitReduction
import Langlands.Representation.RealReductive.UnitaryCartan.StableSmoothExtensionProof
import Langlands.Representation.RealReductive.UnitaryOrbitalDerivativeLimitProof

/-! # Shelstad's stable orbital integral limit on the unitary compact Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive

/-- Shelstad's stable orbital integral limit for products of unitary groups. -/
theorem unitaryStableOrbitalLimit (ι : Type*) [Fintype ι] [DecidableEq ι]
    (n : ℕ) (p : ι → ℕ) : UnitaryStableOrbitalLimitStatement ι n p :=
  unitaryStableOrbitalLimit_of_smoothExtension_and_derivativeLimit p
    (unitaryStableSmoothExtension ι n p) (unitaryOrbitalDerivativeLimit n p)

end Langlands.RealReductive
