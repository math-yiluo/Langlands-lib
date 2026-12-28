import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Endoscopy.Archimedean.InfinitesimalShift
import Langlands.Algebra.LieEnvelopingEquiv

/-! # The twisted infinitesimal character equation -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean Langlands.Algebra.LieEnvelopingEquiv
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v w

/-- In the right covariance convention of `OmegaRepresentation`, pulling the
parameter back by the twist and adding the differential of the character give
parameters of the same central character. The twist used on the Cartan can
be any representative giving the prescribed action on the center. -/
def TwistedInfinitesimalCharacterStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (ω : G →* ℂ), Continuous ω →
  ∃ η : R.complexLieAlgebra →ₗ[ℂ] ℂ, (∀ X Y : R.complexLieAlgebra, η ⁅X, Y⁆ = 0) ∧
    (∀ X : R.lieAlgebra, HasDerivAt (fun t : ℝ => ω (R.exp (t • X)))
      (η ((1 : ℂ) ⊗ₜ[ℝ] X)) 0) ∧
    ∀ {D : Type v} (B : TwistedSpace G D) (δ : D)
      (E : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra),
      (∀ k : R.maximalCompact, ∃ l : R.maximalCompact, B.left k.val δ = B.right δ l.val) →
      (∀ X : R.lieAlgebra, ∃ Y : R.lieAlgebra, E ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y ∧
        ∀ t : ℝ, B.left (R.exp (t • Y)) δ = B.right δ (R.exp (t • X))) →
      ∀ (π : OmegaRepresentation.{u,v,w} B ω), Nontrivial π.ordinary.Space →
        IsAdmissibleLC π.ordinary.action R.maximalCompact →
        ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
          HasInfinitesimalCharacterOnHarishChandraModule R π.ordinary.toFrechet χ →
          ∀ (H : LieSubalgebra ℂ R.complexLieAlgebra) (Λ : H →ₗ[ℂ] ℂ),
            IsHarishChandraParameter H Λ χ →
            ∀ (F : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra) (T : H ≃ₗ[ℂ] H),
              center (enveloping F) = center (enveloping E) →
              (∀ x : H, F x.val = (T x).val) →
              let χ' := χ.comp (center (enveloping E)).toAlgHom
              IsHarishChandraParameter H (Λ.comp T.toLinearMap) χ' ∧
              IsHarishChandraParameter H (Λ + η.comp H.incl.toLinearMap) χ'

end Langlands.Endoscopy.Archimedean
