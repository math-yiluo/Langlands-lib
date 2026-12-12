import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedStatement
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **From tempered regular orbital integrals to the weight estimate** (derived: the
argument of Harish-Chandra 1966, §16, proof of Theorem 4, p. 31, with weighted suprema in
place of `L¹` seminorms): if the orbital integrals of nonnegative compactly supported Schwartz
functions at the regular points of `⁰G` are bounded by finitely many Schwartz seminorms
(`RegularOrbitalIntegralTemperedStatement`), then the orbit function of the weight
`Ξ (1 + σ)^{-r}` is integrable at every regular point for some `r ≥ 0`
(`RegularOrbitalWeightIntegrableStatement`). -/
def RegularOrbitalWeightIntegrableReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  RegularOrbitalIntegralTemperedStatement R → RegularOrbitalWeightIntegrableStatement R

end Langlands.RealReductive
