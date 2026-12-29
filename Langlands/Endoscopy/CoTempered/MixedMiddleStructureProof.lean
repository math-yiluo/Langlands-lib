import Langlands.Endoscopy.CoTempered.MixedMiddleReductionProof
import Langlands.Endoscopy.CoTempered.ArthurRow

/-! # The quotient of the mixed middle induction -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The given inclusion in the mixed middle induction has the swapped
singleton Arthur row as quotient in a nonsplit extension. -/
theorem mixedMiddleStructure : MixedMiddleStructureStatement.{u,t,l} :=
  mixedMiddleStructureReduction.{u,t,l} arthurRow.{u,t,l}

end Langlands.Endoscopy.CoTempered
