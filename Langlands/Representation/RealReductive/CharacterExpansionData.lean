import Langlands.Representation.Archimedean.RealGenericLargeReduction
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Harish-Chandra modules and infinitesimal characters for character expansion

The expansion uses the algebraic classes of the actual Hilbert representations
and compares their actions of the centre of the enveloping algebra.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The bundled module is isomorphic to the module of smooth `K`-finite vectors
with the restriction and derivative actions of `π`. -/
def GKModule.IsOfHilbertRepresentation (X : GKModule.{u, v, w} R)
    (π : HilbertRepresentation.{v, w'} G) : Prop :=
  ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet))
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ),
    X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h)

/-- The centre of the complex enveloping algebra acts through the specified
algebra character. -/
def GKModule.HasInfinitesimalCharacter (X : GKModule.{u, v, w} R)
    (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ z : R.envelopingCenter,
    envelopingAction X.lieAction z.val = algebraMap ℂ (Module.End ℂ X.Space) (ξ z)

end Langlands.RealReductive
