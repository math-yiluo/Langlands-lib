import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationReduction
import Langlands.AbelianScheme.StrictHenselianToricWeilOrthogonalityProof

/-! # The toric part of the fixed Tate module lies in the augmentation submodule -/

universe u

namespace Langlands.AbelianScheme

/-- The inclusion (2.4.6) of SGA 7 I, Exposé IX, Théorème 2.4: for a split torus in the
geometric special fibre of the Néron model over a strictly Henselian discrete valuation ring,
the specialization preimage of its rational `ℓ`-adic Tate module lies in the augmentation
submodule of the monodromy representation. -/
theorem strictHenselianToricKernelAugmentation :
    StrictHenselianToricKernelAugmentationStatement.{u} :=
  strictHenselianToricKernelAugmentationReduction strictHenselianToricWeilOrthogonality

end Langlands.AbelianScheme
