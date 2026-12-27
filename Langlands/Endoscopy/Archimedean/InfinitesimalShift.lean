import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Infinitesimal character shift under a continuous character -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v w r

/-- The logarithmic differential of the multiplier translates the Harish-Chandra
parameter. In fixed linear coordinates, the change of size has a uniform bound
independent of the admissible representations and of their parameters. -/
def InfinitesimalShiftStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (μ : G →* ℂ), Continuous μ →
  ∃ η : R.complexLieAlgebra →ₗ[ℂ] ℂ, (∀ X Y : R.complexLieAlgebra, η ⁅X, Y⁆ = 0) ∧
    (∀ X : R.lieAlgebra, HasDerivAt (fun t : ℝ => μ (R.exp (t • X)))
      (η ((1 : ℂ) ⊗ₜ[ℝ] X)) 0) ∧
    ∀ (π : HilbertRepresentation.{u,v} G) (σ : HilbertRepresentation.{u,w} G)
      (e : π.Space ≃L[ℂ] σ.Space),
      IsAdmissibleLC π.action R.maximalCompact → IsAdmissibleLC σ.action R.maximalCompact →
      (∀ g x, σ.action g (e x) = μ g • e (π.action g x)) →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet χ →
      ∃ χ' : R.envelopingCenter →ₐ[ℂ] ℂ, HasInfinitesimalCharacterOnHarishChandraModule R σ.toFrechet χ' ∧
        ∀ (H : LieSubalgebra ℂ R.complexLieAlgebra) (Λ : H →ₗ[ℂ] ℂ),
          IsHarishChandraParameter H Λ χ →
          let δ := η.comp H.incl.toLinearMap
          IsHarishChandraParameter H (Λ + δ) χ' ∧
          ∀ {E : Type r} [NormedAddCommGroup E] [NormedSpace ℂ E] (j : (H →ₗ[ℂ] ℂ) →ₗ[ℂ] E),
            |‖j (Λ + δ)‖ - ‖j Λ‖| ≤ ‖j δ‖

end Langlands.Endoscopy.Archimedean
