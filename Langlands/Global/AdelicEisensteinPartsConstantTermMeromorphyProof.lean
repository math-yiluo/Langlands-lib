import Langlands.Global.AdelicEisensteinPartsConstantTermMeromorphyReduction
import Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyProof

/-! # Meromorphy of the constant terms of the main part and remainder -/

namespace Langlands.Global

/-- The constant terms of the main part and the remainder have a common holomorphy domain
containing the imaginary points where the ordinary Eisenstein family and the coefficients
are holomorphic. -/
theorem eisensteinPartsConstantTermMeromorphy : EisensteinPartsConstantTermMeromorphyStatement :=
  eisensteinPartsConstantTermMeromorphyReduction relativeEisensteinConstantTermMeromorphy

end Langlands.Global
