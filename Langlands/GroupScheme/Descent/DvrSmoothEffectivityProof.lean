import Langlands.GroupScheme.Descent.DvrSmoothEffectivityOfField
import Langlands.GroupScheme.Descent.FieldSmoothEffectivityProof

/-! # Effective descent of smooth group schemes along faithfully flat DVR extensions -/

universe u

namespace Langlands.GroupScheme.Descent

/-- Effective descent of smooth, separated group schemes of finite type along faithfully flat
extensions of discrete valuation rings (BLR §6.5 Theorem 1, for groups). -/
theorem dvrSmoothGroupSchemeDescent : DvrSmoothGroupSchemeDescentStatement.{u} :=
  dvrSmoothGroupSchemeDescent_of_fieldDescent FieldSmooth.fieldSmoothGroupSchemeDescent

end Langlands.GroupScheme.Descent
