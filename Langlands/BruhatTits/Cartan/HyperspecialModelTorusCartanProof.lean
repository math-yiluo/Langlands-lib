import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanReduction
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof

/-!
# Cartan decomposition at a hyperspecial subgroup relative to a split torus of the model

`hyperspecialModelTorusCartan` proves
`Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`, the covering part of
Getz–Hahn, *An Introduction to Automorphic Representations* (2024), Theorem B.5.4: for a model
`M` of a connected reductive group `G` over a nonarchimedean local field with connected reductive
special fibre, and a maximal split torus `j : S → M` of the model with generic fibre `i`,
`G(F) = K · i(S(F)) · K` for `K = M(𝒪[F])`.

The proof applies `hyperspecialModelTorusCartan_of_centralizer` (the Cartan decomposition reduced
to the centralizer factorization) to
`Langlands.GroupScheme.IntegralModel.hyperspecialModelTorusCentralizer` (every point of `G(F)`
centralizing `i` is `k · i(s)` with `k ∈ K`).
-/

universe u

namespace Langlands.BruhatTits.Cartan

/-- Getz–Hahn Theorem B.5.4 (covering part): `G(F) = K · i(S(F)) · K` for a hyperspecial
subgroup `K = M(𝒪[F])` and a maximal split torus `j : S → M` of the model with generic fibre
`i`. -/
theorem hyperspecialModelTorusCartan : HyperspecialModelTorusCartanStatement.{u} :=
  hyperspecialModelTorusCartan_of_centralizer
    Langlands.GroupScheme.IntegralModel.hyperspecialModelTorusCentralizer

end Langlands.BruhatTits.Cartan
