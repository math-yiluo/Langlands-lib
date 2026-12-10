import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.SplitComponent

/-!
# Central character of normalized induction

The scalar action of the centre of the zero Levi gives a scalar action of the
centre of the ambient group on the normalized induced representation.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean (linearRepresentation)

universe u v w

/-- Normalized induction of a Hilbert representation with a group central
character has a group central character. -/
def NormalizedInductionCentralCharacterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (ωM : Subgroup.center P.zeroLeviSubgroup →* ℂˣ),
    HasCentralCharacter P.zeroLevi (linearRepresentation σ.action) ωM →
    ∃ ω : Subgroup.center G →* ℂˣ,
      HasCentralCharacter R (linearRepresentation (P.normalizedInduction σ ν).action) ω

end Langlands.RealReductive
