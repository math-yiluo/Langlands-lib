import Langlands.Representation.Archimedean.RealGenericLargeReduction
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent

/-! # Characters of irreducible admissible representations -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- An irreducible admissible Fréchet representation has a continuous character on the
group centre. On its Harish-Chandra module the `Ad(G)`-fixed central elements of the
enveloping algebra act by scalars, and in inner type the whole centre acts by scalars. -/
def IrreducibleAdmissibleCharactersStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G),
    IsTopologicallyIrreducibleLC π.action → IsAdmissibleLC π.action R.maximalCompact →
    (∃ χ : Subgroup.center G →* ℂˣ, Continuous χ ∧
      HasCentralCharacter R π.linearRepresentation χ) ∧
    ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
      IsHarishChandraModuleOf R π ρ dπ →
      (R.IsInnerType → HasInfinitesimalCharacter dπ) ∧
      ∀ z ∈ R.envelopingCenter, (∀ g : G, R.envelopingAdjoint g z = z) →
        ∃ c : ℂ, envelopingAction dπ z =
          algebraMap ℂ (Module.End ℂ (harishChandraSpace R π)) c

end Langlands.RealReductive
