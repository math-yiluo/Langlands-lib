import Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityProof
import Langlands.AbelianScheme.StrictHenselianFiniteToricWeilOrthogonalityReduction

/-! # Orthogonality of the toric and fixed parts under a polarization -/

universe u

namespace Langlands.AbelianScheme

/-- The toric part is orthogonal to the fixed part for the rational `ℓ`-adic Weil pairing
along the Mumford homomorphism of an ample line bundle. -/
theorem strictHenselianToricWeilOrthogonality :
    StrictHenselianToricWeilOrthogonalityStatement.{u} :=
  strictHenselianToricWeilOrthogonality_of_finite strictHenselianFiniteToricWeilOrthogonality

end Langlands.AbelianScheme
