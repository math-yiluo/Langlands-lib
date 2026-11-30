import Langlands.Correspondence.Laumon.FourierTypesReduction
import Langlands.Correspondence.Laumon.FourierTypesExceptionalProof

/-!
# Laumon's three perverse Weil types and their Fourier exchange: the proof

This module proves `Langlands.Henniart.Laumon.WeilFourierTypeExchangeStatement` (module
`Langlands.Correspondence.Laumon.FourierTypes`) as
`Langlands.Henniart.Laumon.weilFourierTypeExchange`, by applying the reduction
`weilFourierTypeExchange_of_exceptionalKernelMorphism` to the theorem
`exceptionalKernelMorphism`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Laumon's three perverse Weil types and their Fourier exchange.** Every simple perverse Weil
complex on the affine line has punctual, kernel or nonexceptional type; the Fourier transform
exchanges the punctual and kernel complexes of a closed point datum and preserves the
nonexceptional type. -/
theorem weilFourierTypeExchange : WeilFourierTypeExchangeStatement.{u} :=
  weilFourierTypeExchange_of_exceptionalKernelMorphism exceptionalKernelMorphism

end Langlands.Henniart.Laumon
