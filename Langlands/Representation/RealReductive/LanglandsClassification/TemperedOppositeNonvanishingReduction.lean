import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeNonvanishingReductionStatement
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeNonvanishing

/-!
# Proof that the Harish-Chandra majorant gives a nonzero scalar opposite integral

`OppositeRadicalXiMajorantStatement R` implies `TemperedOppositeNonvanishingStatement R`
(`temperedOppositeNonvanishingReduction`); the argument is
`TemperedOpposite.temperedOppositeNonvanishing_of_majorant`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The Harish-Chandra majorant on the opposite radical gives a nonzero scalar opposite
integral.** -/
theorem temperedOppositeNonvanishingReduction (R : RealReductiveGroup 𝔸 G) :
    TemperedOppositeNonvanishingReductionStatement.{u, v, w} R :=
  TemperedOpposite.temperedOppositeNonvanishing_of_majorant R

end Langlands.RealReductive
