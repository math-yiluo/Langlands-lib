import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.LeviGroup

/-!
# The Lie algebra of the zero Levi subgroup
-/

universe u v

namespace Langlands.RealReductive

/-- In the ambient algebra, the Lie algebra of the realized zero Levi subgroup
is the trace-orthogonal complement of the split component in its centralizer.
See Knapp, Chapter V, §5, printed p. 133, properties (i) and (v) and (5.7). -/
def ZeroLeviLieAlgebraStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R) (X : 𝔸),
      X ∈ P.zeroLevi.lieAlgebra ↔
        ∃ hX : X ∈ R.lieAlgebra, (⟨X, hX⟩ : R.lieAlgebra) ∈ P.zeroLeviLieAlgebra

end Langlands.RealReductive
