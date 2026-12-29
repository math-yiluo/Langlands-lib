import Langlands.Endoscopy.LieKernel.CartanSaturation
import Langlands.Endoscopy.LieKernel.OrbitalLocalBound

namespace Langlands.Endoscopy.LieKernel

universe u

def CartanSaturationReductionStatement : Prop :=
  CartanSaturationStatement.{u,u} → OrbitalLocalBoundStatement.{u}

end Langlands.Endoscopy.LieKernel
