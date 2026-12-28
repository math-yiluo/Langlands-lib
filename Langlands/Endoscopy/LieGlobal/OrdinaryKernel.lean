import Langlands.Endoscopy.LieGlobal.OrdinaryReduction
import Langlands.Endoscopy.LieTrace.OrdinaryUnit

/-! # The ordinary Lie kernel implication from uniform Lie units -/

namespace Langlands.Endoscopy.LieGlobal

/-- The rank-uniform ordinary Lie unit identity implies the kernel comparison
at every characteristic-zero nonarchimedean local field, including inner forms.
The target uses the given compatible kernels and all regular parameters. -/
def OrdinaryKernelStatement : Prop :=
  LieTrace.OrdinaryUnitStatement → OrdinaryKernels.{0}

end Langlands.Endoscopy.LieGlobal
