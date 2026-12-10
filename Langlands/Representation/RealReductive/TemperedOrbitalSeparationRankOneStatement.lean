import Langlands.Representation.RealReductive.SplitRankOne
import Langlands.Representation.RealReductive.TemperedOrbitalSeparationStatement

/-!
# Separation of regular orbital integrals in split rank at most one

The split-rank restriction of `TemperedOrbitalSeparationStatement` retains the
Schwartz space, tempered pairings and conclusion for all regular orbital measures.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Separation of regular orbital integrals of Schwartz functions by tempered characters,
when every θ-stable Cartan has split rank at most one modulo the central split Lie
algebra. -/
def TemperedOrbitalSeparationRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → TemperedOrbitalSeparationStatement.{u, v, w} R

end Langlands.RealReductive
