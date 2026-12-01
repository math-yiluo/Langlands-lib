import Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts
import Langlands.Geometry.Building.SU3Regression.RootGradedIndexProof

/-!
# The quasi-split `SU_3`: proof of the reduced-building statement

`su3ReducedBuilding` proves `SU3ReducedBuildingStatement` (KP §3.2(f)): every chamber of the
reduced building has two vertices; for `E/F` unramified a vertex has `q³ + 1` chambers if it
lies in the `G(F)`-orbit of an unramified base point and `q + 1` chambers otherwise, and of the
two vertices of a chamber exactly one lies in that orbit; for `E/F` ramified every vertex has
`q + 1` chambers.

The counting argument is `su3_reducedBuilding_of_index`
(`Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts`), which takes the indices
`[U_ψ : U_{ψ+}]` of the affine root groups as a hypothesis; `su3RootGradedIndex`
(`Langlands.Geometry.Building.SU3Regression.RootGradedIndexProof`, KP Lemma 3.2.5) supplies
them for the valuation building data underlying the datum.
-/

noncomputable section

universe u

namespace Langlands.Geometry.Building

/-- **The reduced building of `SU_3`** (KP §3.2(f)). For every KP building datum of the
quasi-split `SU_3` satisfying the group axioms, the incidence numbers of chambers and vertices
are those of `SU3ReducedBuildingStatement`. -/
theorem su3ReducedBuilding : SU3ReducedBuildingStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D hD
  exact su3_reducedBuilding_of_index D hD
    (fun b ψ hψ => su3RootGradedIndex F E H w hw D.base.toValuationBuildingData b ψ hψ)

end Langlands.Geometry.Building
