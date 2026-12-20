import Langlands.Endoscopy.Weighted.RadicalNormalizationReduction
import Langlands.Endoscopy.Weighted.RadicalChangeProof

/-!
# Radical normalization: the unconditional statement

Combines the reduction `radicalNormalization_of_radicalChange` with the change of variable
`radicalChangeStatement` to prove `RadicalNormalizationStatement`.
-/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t v w l

/-- The radical normalization: the opposite determinant identities and the normalized
integral formula on the rational radical. -/
theorem radicalNormalization : RadicalNormalizationStatement.{t,v,w,l} :=
  radicalNormalization_of_radicalChange radicalChangeStatement.{t}

end Langlands.Endoscopy.Weighted.Unramified
