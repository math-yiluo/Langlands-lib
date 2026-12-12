import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiIntegrableStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantStatement

/-!
# The uniform majorant on the opposite radical from its integrability

The integrability of `n̄ ↦ exp (-(η + ρ)(H_P(n̄))) Ξ_M(m_P(n̄))` on `N̄` implies the
existence of one integrable majorant for all left translates by a compact set
(the uniformity in Borel–Wallach 2000, IV.4.2, printed p. 84).
-/

noncomputable section

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If the Harish-Chandra majorant is integrable on the opposite radical, then for every
compact set of left translates it has one integrable majorant. -/
def OppositeRadicalXiMajorantReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  OppositeRadicalXiIntegrableStatement R → OppositeRadicalXiMajorantStatement R

end Langlands.RealReductive
