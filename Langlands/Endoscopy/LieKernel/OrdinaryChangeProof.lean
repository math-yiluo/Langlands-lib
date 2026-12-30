import Langlands.Endoscopy.LieKernel.OrdinaryChangeReduction
import Langlands.Endoscopy.LieKernel.WeilRootChangeProof
import Langlands.Endoscopy.LieKernel.RelativeValueUniqueProof
import Langlands.Endoscopy.LieKernel.OrdinaryRationalImagesProof

/-! # Invariance of the ordinary Lie kernel comparison and variation of Δ -/

namespace Langlands.Endoscopy.LieKernel

universe u

/-- Change the Fourier data on both Lie algebras and compare the transfer factors. -/
theorem ordinaryChange : OrdinaryChangeStatement.{u} :=
  ordinaryChange_of weilRootChange relativeValueUnique ordinaryRationalImages

end Langlands.Endoscopy.LieKernel
