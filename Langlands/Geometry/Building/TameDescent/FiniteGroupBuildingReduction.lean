import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingReductionStatement
import Langlands.Geometry.Building.TameDescent.FixedPointEmbeddingProperties

/-!
# Proof of the reduction of KP Theorem 12.7.1(1), (3)

`finiteGroupBuildingReduction` proves `FiniteGroupBuildingReductionStatement`: the map given
by `FiniteGroupBuildingExistenceStatement` satisfies the parahoric clause by
`MaximalUnramified.IsFixedPointEmbedding.hasZeroParahoricComparison` and
`UnramifiedZeroPointsMapStatement`, and is unique by
`MaximalUnramified.IsFixedPointEmbedding.unique`.
-/

universe u

open CategoryTheory

namespace Langlands.Geometry.Building

/-- KP Theorem 12.7.1(1), (3) with uniqueness over `K = F^ur` follows from the existence of the
fixed-point map and the functoriality of `G(K)^0`. -/
theorem finiteGroupBuildingReduction : FiniteGroupBuildingReductionStatement.{u} := by
  intro hex hmap F _ _ _ _ H _ hH Θ _ _ hp θ C c hc G _ j hj hG hcent BH BG ρ hρ
  obtain ⟨emb, hemb⟩ := hex F H hH Θ hp θ C c hc G j hj hG hcent BH BG ρ hρ
  exact ⟨emb, hemb, hemb.hasZeroParahoricComparison (hmap F G H (j ≫ c)),
    fun emb' hemb' => hemb.unique hemb'⟩

end Langlands.Geometry.Building
