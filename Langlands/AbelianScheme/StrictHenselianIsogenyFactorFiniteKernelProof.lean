import Langlands.AbelianScheme.StrictHenselianIsogenyFactorFiniteKernelReduction
import Langlands.CommutativeAlgebra.StrictHenselianFiniteSeparableDvrExtensionProof
import Langlands.AbelianScheme.UnipotentMonodromyDivisibleTorsionProof
import Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationProof
import Langlands.AbelianScheme.NeronIsogenyFactorImageDimensionProof
import Langlands.AbelianScheme.SemiabelianTorsionImageFiniteKernelProof

/-! # The finite-kernel map from the geometric special identity component -/

universe u

namespace Langlands.AbelianScheme

/-- In the isogeny-factor setting of `StrictHenselianIsogenyFactorFiniteKernelStatement`,
unipotent monodromy and the geometric semiabelian reduction of `J` over `L'` give a
homomorphism from the geometric special identity component of the Néron model of `A`
to a split semiabelian group over the same field, with finite scheme-theoretic kernel. -/
theorem strictHenselianIsogenyFactorFiniteKernel :
    StrictHenselianIsogenyFactorFiniteKernelStatement.{u} :=
  strictHenselianIsogenyFactorFiniteKernel_of_prerequisites
    Langlands.CommutativeAlgebra.strictHenselianFiniteSeparableDvrExtension
    unipotentMonodromyDivisibleTorsion
    neronDivisibleTorsionSpecialization
    neronIsogenyFactorImageDimension
    semiabelianTorsionImageFiniteKernel

end Langlands.AbelianScheme
