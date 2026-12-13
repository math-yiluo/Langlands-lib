import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiIntegrableProof
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantReductionProof

/-!
# Open-chamber spherical majorant on the opposite radical

The integrability at the identity and the compact-translate estimate give the
uniform majorant of Borel and Wallach, Lemma IV.4.2 (printed p. 84).
-/

noncomputable section

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The open-chamber spherical weight has an integrable majorant uniform over
compact sets of left translates on the opposite radical. -/
theorem oppositeRadicalXiMajorant (R : RealReductiveGroup 𝔸 G) :
    OppositeRadicalXiMajorantStatement R :=
  oppositeRadicalXiMajorantReduction R (oppositeRadicalXiIntegrable R)

end Langlands.RealReductive
