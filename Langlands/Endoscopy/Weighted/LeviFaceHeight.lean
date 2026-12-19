import Langlands.Endoscopy.Weighted.LeviFaceHeightProof
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof
import Langlands.GroupScheme.Rational.SplitTorusRootNegationProof

/-! # Actual heights on the Levi subgroups of the faces of the connected centralizer -/

universe u v w w'

namespace Langlands.Endoscopy.Weighted

/-- **Actual heights on the Levi subgroups of the faces** (Waldspurger §4.4, pp. 146–147): for
each face `Q` of the chambers of the connected centralizer, with its Levi subgroup `L_Q` and the
subgroup `K_η ∩ L_Q(F)`, there are actual height data on `L_Q`. -/
theorem leviFaceHeight : LeviFaceHeightStatement.{u, v, w, w'} :=
  leviFaceHeight_of GroupScheme.IntegralModel.torusModelCocharacter
    GroupScheme.splitTorusRootNegation

end Langlands.Endoscopy.Weighted
