import Langlands.GroupScheme.IntegralModel.CoverLeviModel
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModel
import Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModel

/-! # Reducing models of Levi preimages in the simply connected cover to two model inputs

The proposition `CoverLeviModelReductionStatement` asserts that `CoverLeviModelStatement`
(reductive models of the preimages `L_sc ⊇ R_sc` in the simply connected cover of Levi
subgroups `L ⊇ R`) follows from `SimplyConnectedCoverModelStatement` (a reductive model of the
simply connected cover whose integral points are the preimage of the given hyperspecial
subgroup, with a torus model) and `TorusCentralizerTorusModelStatement` (reductive models of
centralizers of split tori that contain the given torus model). This file states the
implication and does not prove it.
-/

universe u

namespace Langlands.GroupScheme

/-- **Reduction of `CoverLeviModelStatement` to two model inputs.** If the simply connected
cover of the derived group of a group with a reductive model has a reductive model with the
preimage integral points and a torus model (`SimplyConnectedCoverModelStatement`), and
centralizers of split tori containing a maximal torus with a torus model have reductive models
containing that torus model (`TorusCentralizerTorusModelStatement`), then the preimages in the
simply connected cover of Levi subgroups have the reductive models of
`CoverLeviModelStatement`. -/
def CoverLeviModelReductionStatement : Prop :=
  SimplyConnectedCoverModelStatement.{u} → TorusCentralizerTorusModelStatement.{u} →
    CoverLeviModelStatement.{u}

end Langlands.GroupScheme
