import Langlands.Endoscopy.TwistedSpace
import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # The action of a topological twisted space on the enveloping center -/

noncomputable section
open Langlands.RealReductive Langlands.Algebra.LieEnvelopingEquiv

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v

/-- The differential at a twisted point, specified by the exponential relation. -/
def IsTwistedDifferential {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    {D : Type v} (B : TwistedSpace G D) (δ : D) (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) : Prop :=
  ∀ X, B.left (R.exp (A X)) δ = B.right δ (R.exp X)

/-- A topological twisted space has a point suitable for compact restriction
and a unique differential at each point. For inner type the action of this
differential on the complex enveloping center is independent of the point. -/
def TwistedCenterActionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    {D : Type v} [TopologicalSpace D] (B : TwistedSpace G D), B.IsTopological →
    (∃ δ : D, ∀ k : R.maximalCompact, ∃ l : R.maximalCompact, B.left k.val δ = B.right δ l.val) ∧
    (∀ δ : D, ∃! A, IsTwistedDifferential R B δ A) ∧
    (R.IsInnerType → ∃! ζ : R.envelopingCenter ≃ₐ[ℂ] R.envelopingCenter,
      ∀ (δ : D) (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra), IsTwistedDifferential R B δ A →
        center (enveloping (complex A)) = ζ)

end Langlands.Endoscopy.Archimedean
