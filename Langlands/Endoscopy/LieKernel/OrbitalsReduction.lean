import Langlands.Endoscopy.LieKernel.OrbitalOriginBound
import Langlands.Endoscopy.LieKernel.Orbitals

/-! # The one-test criterion for regular orbital integrals -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- The five properties of regular orbital integrals are equivalent to testing
boundedness at zero on one compact open neighbourhood per regular centralizer. -/
def OrbitalsReductionStatement : Prop :=
  OrbitalsStatement.{u} ↔ OrbitalOriginBoundStatement.{u}

end Langlands.Endoscopy.LieKernel
