import Langlands.Endoscopy.LieKernel.ChangeReduction
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Endoscopy.LieKernel.RegularLocusProof

/-! # The pointwise kernel under changes of Fourier phase and torus measures

The theorem `Langlands.Endoscopy.LieKernel.kernelChange` proves `KernelChangeStatement`.
-/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- Changing the Fourier phase, the trace pairing and the torus measures of a normalized
kernel is governed by the unique automorphism relating the two pairings, and the pointwise
kernel changes by the determinant and coefficient laws of `KernelChangeStatement`. -/
theorem kernelChange : KernelChangeStatement.{u} :=
  ChangeReduction.kernelChange_of fourier RegularLocusProof.regularLocus

end Langlands.Endoscopy.LieKernel
