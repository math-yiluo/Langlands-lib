import Langlands.Stabilization.Elliptic.DualIsomorphismRealization
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationStatement

/-! # Reduction of the realization of matrix L-group isomorphisms to two structural statements -/

namespace Langlands.Stabilization.Elliptic

/-- The conjugacy of maximal tori in connected algebraic matrix groups
(`StandardModel.MatrixMaximalTorusConjugacyStatement`) and the realization of based,
Galois-equivariant isomorphisms of root data by isomorphisms of groups with Galois pinning data
(`GroupScheme.QuasiSplitPinnedRealizationStatement`, for fields in `Type`) together imply
`DualIsomorphismRealizationStatement`. -/
def DualIsomorphismRealizationReductionStatement : Prop :=
  StandardModel.MatrixMaximalTorusConjugacyStatement →
    GroupScheme.QuasiSplitPinnedRealizationStatement.{0} →
    DualIsomorphismRealizationStatement

end Langlands.Stabilization.Elliptic
