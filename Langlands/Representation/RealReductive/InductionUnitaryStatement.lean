import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.ParabolicSubgroups

/-! # Unitarity of normalized parabolic induction -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- For a linear real reductive group of inner type, normalized induction
from a unitary representation of `M` with an imaginary exponent is unitary:
the action of `G` preserves the inner product of the induced space. This is
the unitarity clause of `InductionBasicStatement`. See Knapp 1986, §VII.2,
property (1), printed pp. 169–170. -/
def InductionUnitaryStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R),
    R.IsInnerType →
    ∀ (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      σ.IsUnitary → (∀ H : P.splitPart, (ν H).re = 0) →
      (P.normalizedInduction σ ν).IsUnitary

end Langlands.RealReductive
