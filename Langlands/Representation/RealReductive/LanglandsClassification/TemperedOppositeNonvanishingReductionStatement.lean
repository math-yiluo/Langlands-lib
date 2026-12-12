import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantStatement
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeNonvanishingStatement

/-!
# The scalar opposite integral is nonzero, given the Harish-Chandra majorant

The integrable Harish-Chandra majorant on the opposite unipotent radical implies the
nonvanishing of one scalar opposite integral.
-/

noncomputable section

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `OppositeRadicalXiMajorantStatement R` implies `TemperedOppositeNonvanishingStatement R`. -/
def TemperedOppositeNonvanishingReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  OppositeRadicalXiMajorantStatement R → TemperedOppositeNonvanishingStatement.{u, v, w} R

end Langlands.RealReductive
