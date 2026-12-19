import Langlands.Endoscopy.Weighted.LeviCoverHeightInputs
import Langlands.GroupScheme.IntegralModel.CoverLeviModel

/-! # Good position of `K_SC` on `L_sc` from reductive models of the preimages of Levi subgroups

The statement `LeviCoverPositionReductionStatement` says that the existence of reductive models
of the preimages of Levi subgroups in the simply connected cover (`CoverLeviModelStatement`)
implies the good position of `K_SC` with respect to the preimage `L_sc` of a face Levi subgroup
and the Iwasawa decomposition of `L_sc(F)` (`LeviCoverPositionStatement`). See the Markdown page
for the route.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Langlands.GroupScheme

universe u v w w'

/-- **Good position of `K_SC` on `L_sc` from reductive models of the preimages of Levi
subgroups.** The reductive models of the preimages of Levi subgroups in the simply connected
cover (`CoverLeviModelStatement`) imply the good position of `K_SC` with respect to
`L_sc ⊇ R_sc` and the Iwasawa decomposition of `L_sc(F)` (`LeviCoverPositionStatement`). -/
def LeviCoverPositionReductionStatement : Prop :=
  CoverLeviModelStatement.{u} → LeviCoverPositionStatement.{u, v, w, w'}

end Langlands.Endoscopy.Weighted
