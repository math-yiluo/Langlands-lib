import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantStatement
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeNonvanishingStatement

/-!
# Reduction of the open-chamber opposite intertwiner

The scalar opposite intertwining formula follows from admissibility of normalized induction,
the conjugation modulus of Haar measure on the opposite radical, the Harish-Chandra majorant,
and the nonvanishing of one scalar integral.
-/

noncomputable section

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `InductionBasicStatement` together with the conjugation modulus, the majorant and the
nonvanishing statements for `R` implies `TemperedOppositeIntertwiningStatement R`. -/
def TemperedOppositeIntertwiningReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  InductionBasicStatement.{u, v, w} → OppositeRadicalConjugationStatement R →
    OppositeRadicalXiMajorantStatement R → TemperedOppositeNonvanishingStatement.{u, v, w} R →
    TemperedOppositeIntertwiningStatement.{u, v, w} R

end Langlands.RealReductive
