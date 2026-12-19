import Langlands.GroupScheme.IntegralModel.TorusCentralizerModelReduction
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof

/-! # Reductive models of centralizers of split tori: proof -/

universe u

namespace Langlands.GroupScheme.IntegralModel

/-- **Reductive models of centralizers of split tori.** Over a nonarchimedean local field, the
centralizer `R = Z_D(A)` of a split torus `A` that contains a maximal torus `T` of `D` with a
reductive model `𝒯 ⟶ 𝒟` has a reductive model `ℛ ⟶ 𝒟` extending `R ⟶ D` whose integral points
are `𝒟(𝒪) ∩ R(F)`. -/
theorem torusCentralizerModel : TorusCentralizerModelStatement.{u} :=
  torusCentralizerModel_of_torusModelCocharacter torusModelCocharacter

end Langlands.GroupScheme.IntegralModel
