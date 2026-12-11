import Langlands.Representation.RealReductive.KFiniteMultiplierStatement
import Langlands.Representation.RealReductive.RegularizedMeasureExistenceStatement
import Langlands.Representation.RealReductive.TraceAdditivityStatement

/-!
# Regularized central measures from Casimir multipliers

The Casimir multipliers of `KFiniteMultiplierStatement`, applied to a central measure `φ dk`
on `K`, give smooth bi-`K`-finite functions supported near `K` with the traces of `φ dk`; the
additivity of traces (`TraceAdditivityStatement`) passes from irreducible representations to
representations of finite length. This file states that
`KFiniteMultiplierStatement` and `TraceAdditivityStatement` imply
`RegularizedMeasureExistenceStatement`.
-/

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Regularized central measures from Casimir multipliers.** For `R` and a Borel measurable
structure on `⊤ : Subgroup G`, the existence of Casimir multipliers on `K`-finite distributions
(`KFiniteMultiplierStatement`) and the additivity of traces (`TraceAdditivityStatement`) imply
the existence of smooth bi-`K`-finite functions with the traces of a central measure on `K`
(`RegularizedMeasureExistenceStatement`). The universe levels are those of `𝔸`, of `G` and of
the Hilbert spaces, the same in the three statements. -/
def RegularizedMeasureFromMultiplierStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  KFiniteMultiplierStatement.{u, v, w} R → TraceAdditivityStatement.{u, v, w} R →
  RegularizedMeasureExistenceStatement.{u, v, w} R

end Langlands.RealReductive
