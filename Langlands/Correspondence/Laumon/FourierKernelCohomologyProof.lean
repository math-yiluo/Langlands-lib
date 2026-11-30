import Langlands.Correspondence.Laumon.FourierKernelConvolution
import Langlands.Correspondence.Laumon.AffineLineCompactCohomologyProof
import Langlands.Correspondence.Laumon.ArtinSchreierLineCompactCohomologyVanishingProof

/-!
# The arithmetic composite Fourier kernel: proof

This module proves `ArithmeticFourierKernelCohomologyStatement` of the module
`FourierRealization`: for a finite field `k`, a prime `ℓ ≠ char k` and a nontrivial additive
character `ψ`, the compact support convolution `Rp₁₃!(p₁₂^* Lψ(xx') ⊗ p₂₃^* Lψ(x'x''))` of two
arithmetic Fourier kernels is the pushforward of `Λ(-1)[-2]` along the antidiagonal
`x ↦ (x, -x)` (Laumon 1987, proof of Proposition (1.2.2.2), pp. 142–143).

The theorem `arithmeticFourierKernelCohomology` applies the reduction
`arithmeticFourierKernelCohomologyReduction` of the module `FourierKernelConvolution` to the
vanishing `artinSchreierLineCompactCohomologyVanishing` and to the computation
`affineLineCompactCohomology` of the compactly supported cohomology of the affine line.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The arithmetic composite Fourier kernel.** The compact support convolution of two arithmetic
Fourier kernels of a nontrivial character is the antidiagonal pushforward of `Λ(-1)[-2]`. -/
theorem arithmeticFourierKernelCohomology : ArithmeticFourierKernelCohomologyStatement.{u} :=
  arithmeticFourierKernelCohomologyReduction artinSchreierLineCompactCohomologyVanishing
    affineLineCompactCohomology

end Langlands.Henniart.Laumon
