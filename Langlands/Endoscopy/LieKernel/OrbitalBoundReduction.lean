import Langlands.Endoscopy.LieKernel.CartanCompactness
import Langlands.Endoscopy.LieKernel.OrbitalBound
import Langlands.Endoscopy.LieKernel.OrbitalLocalBound

/-! # Harish-Chandra's bound on one Cartan from local boundedness -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The properness of the conjugation map on a regular Cartan and the local boundedness of
normalized orbital integrals on that Cartan together give the bound of
`OrbitalBoundStatement`. -/
def OrbitalBoundReductionStatement : Prop :=
  CartanPropernessStatement.{u} → OrbitalLocalBoundStatement.{u} → OrbitalBoundStatement.{u}

end Langlands.Endoscopy.LieKernel
