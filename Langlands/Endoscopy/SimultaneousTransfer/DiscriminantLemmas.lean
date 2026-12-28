import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.StableDiscriminant

/-! # Determinants and adjoint differentials for discriminant comparisons -/

namespace Langlands.Endoscopy.SimultaneousTransfer

open private LeviDiscriminant.detModuloKernel_exact from
  Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
open private RegularSlice.continuous_adjoint from
  Langlands.Endoscopy.SimultaneousTransfer.StableDiscriminant

/-- An injective quotient action leaves the sequence exact after dividing the first
two terms by the respective kernels. -/
alias LeviDiscriminant.detModuloKernel_exact := LeviDiscriminant.detModuloKernel_exact

/-- Scalar coordinates of the twisted adjoint differential vary continuously. -/
alias RegularSlice.continuous_adjoint := RegularSlice.continuous_adjoint

end Langlands.Endoscopy.SimultaneousTransfer
