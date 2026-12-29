import Langlands.Endoscopy.Archimedean.CartanTwistRepresentative
import Langlands.Endoscopy.Archimedean.TwistedCenterAction

/-! # Weyl orbits of infinitesimal characters of omega-representations -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieEnvelopingEquiv
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v w

/-- For inner type, the inverse twist of the infinitesimal character of an
admissible omega-representation with scalar center action is its translate
by the differential of the character. The character of the enveloping center
exists uniquely when the ordinary representation is irreducible. -/
def OmegaSpectralParametersStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (ω : G →* ℂ), Continuous ω →
  ∃ η : R.complexLieAlgebra →ₗ[ℂ] ℂ, (∀ X Y : R.complexLieAlgebra, η ⁅X, Y⁆ = 0) ∧
    (∀ X : R.lieAlgebra, HasDerivAt (fun t : ℝ => ω (R.exp (t • X)))
      (η ((1 : ℂ) ⊗ₜ[ℝ] X)) 0) ∧
    ∀ {D : Type v} [TopologicalSpace D] (B : TwistedSpace G D), B.IsTopological →
    ∃ ζ : R.envelopingCenter ≃ₐ[ℂ] R.envelopingCenter,
      (∀ δ : D, ∃ A, IsTwistedDifferential R B δ A ∧ center (enveloping (complex A)) = ζ) ∧
      ∀ H : LieSubalgebra ℂ R.complexLieAlgebra, IsSplitCartan H →
        (∃ T, IsCartanRepresentative H ζ T) ∧
        ∀ T, IsCartanRepresentative H ζ T →
        ∀ π : OmegaRepresentation.{u,v,w} B ω, IsAdmissibleLC π.ordinary.action R.maximalCompact →
          (π.ordinary.IsIrreducible → ∃! χ,
            HasInfinitesimalCharacterOnHarishChandraModule R π.ordinary.toFrechet χ) ∧
          (Nontrivial π.ordinary.Space → ∀ χ,
            HasInfinitesimalCharacterOnHarishChandraModule R π.ordinary.toFrechet χ →
            let P := parameterSet H χ
            let P' := parameterSet H (χ.comp ζ.toAlgHom)
            P.Nonempty ∧ (fun Λ => Λ.comp T.toLinearMap) '' P = P' ∧
              (fun Λ => Λ + η.comp H.incl.toLinearMap) '' P = P')

end Langlands.Endoscopy.Archimedean
