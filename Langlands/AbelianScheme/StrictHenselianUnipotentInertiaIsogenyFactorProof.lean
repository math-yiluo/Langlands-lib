import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaIsogenyFactorReduction
import Langlands.AbelianScheme.FiniteKernelSplitSemiabelianProof
import Langlands.AbelianScheme.StrictHenselianIsogenyFactorFiniteKernelProof

/-! # Descent of semiabelian reduction to an isogeny factor with unipotent inertia -/

universe u

namespace Langlands.AbelianScheme

/-- Over a strictly Henselian discrete valuation ring, an isogeny factor with unipotent
inertia has geometric semiabelian reduction if the covering abelian variety has geometric
semiabelian reduction over the given finite separable extension. -/
theorem strictHenselianUnipotentInertiaIsogenyFactor :
    StrictHenselianUnipotentInertiaIsogenyFactorStatement.{u} :=
  strictHenselianUnipotentInertiaIsogenyFactorReduction
    finiteKernelSplitSemiabelian strictHenselianIsogenyFactorFiniteKernel

end Langlands.AbelianScheme
