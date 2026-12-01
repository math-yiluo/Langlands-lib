import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadDescentStatement
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGaloisInvariance
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadDescent

/-! # Proof: unramified descent of the minimal congruent Moy–Prasad groups -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000

universe u

namespace Langlands.Geometry.Building

/-- **KP Remark 13.2.3 and Proposition 9.8.3(2)** for the minimal congruent torus filtration.
For every special-torus apartment lift `L` of building data `P` satisfying the apartment
axioms, every point `x` and every depth `r`, the group `G(K)ᵐᶜ_{e x, r}`, `K = F^ur`, is
stable under every `σ ∈ Aut(K/F)`, and the image of `P_{x,r}` in `G(K)` is its subgroup of
`Aut(K/F)`-fixed points. -/
theorem minimalCongruentMoyPrasadDescent : MinimalCongruentMoyPrasadDescentStatement.{u} := by
  intro F _ _ _ _ G _ P hP h t L x r K Q fixed
  exact ⟨fun σ => L.map_rationalConjugate_minimalCongruentMoyPrasad σ x r,
    L.map_minimalCongruentMoyPrasad_eq hP h x r⟩

end Langlands.Geometry.Building
