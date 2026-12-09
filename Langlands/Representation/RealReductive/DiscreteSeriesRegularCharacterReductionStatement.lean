import Langlands.Representation.Archimedean.HarishChandraRegularCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterStatement

/-! # The regular character of a discrete series from Harish-Chandra's regularity theorem -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- For every linear real reductive group, Harish-Chandra's regularity theorem for the
characters of irreducible unitary representations of groups of the Harish-Chandra class
(`HarishChandraRegularCharacterStatement`, here for the groups `⁰G`, their Lie algebras and
the Hilbert spaces of the representations) implies that every discrete series of `G` modulo
`A_G` has a regular character function on `⁰G` (`DiscreteSeriesRegularCharacterStatement`). -/
def DiscreteSeriesRegularCharacterReductionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    Langlands.Archimedean.HarishChandraRegularCharacterStatement.{u, u, v, w} →
      DiscreteSeriesRegularCharacterStatement.{u, v, w} R

end Langlands.RealReductive
