import Langlands.Endoscopy.CoTempered.MixedPairInputs
import Langlands.Endoscopy.CoTempered.MixedRows

/-! # Reduction of the mixed middle quotient to existence of Arthur rows -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- Existence of Arthur rows suffices to identify the cokernel of the given
inclusion in the isolated middle block, with the same inclusion and a nonsplit
extension. The larger induced extension is part of `MixedMiddleStructureStatement`. -/
def MixedMiddleStructureReductionStatement : Prop :=
  ArthurRowStatement.{u,t,l} → MixedMiddleStructureStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
