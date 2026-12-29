import Langlands.Endoscopy.Archimedean.OmegaSpectralParameters
import Langlands.Endoscopy.Archimedean.CentralShift
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.GeneralizedTraceCharacter

/-! # Common infinitesimal characters of all composition factors -/

noncomputable section
open Langlands.RealReductive Langlands.Archimedean Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieEnvelopingEquiv
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v w

/-- Every simple subquotient of the ordinary Harish-Chandra module has the
specified infinitesimal character. -/
def CommonInfinitesimalCharacter {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{u,w} G) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  let X := GKModule.ofRepresentation V.toFrechet (harishChandraKAction R _)
    (harishChandraLieAction R _) (isHarishChandraModuleOf_harishChandra R _)
  ∀ a b : X.StableLattice, a ⋖ b → (X.subquotient a b).HasInfinitesimalCharacter χ

/-- A finite-length module with a common infinitesimal character belongs to
one generalized block. The orbit equation holds on the whole block. -/
def PrimarySpectralCharacterStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    (∀ (V : HilbertRepresentation.{u,w} G) (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
      (GKModule.ofRepresentation V.toFrechet (harishChandraKAction R _)
        (harishChandraLieAction R _) (isHarishChandraModuleOf_harishChandra R _)).HasFiniteLength →
      CommonInfinitesimalCharacter R V χ → HasGeneralizedInfinitesimalCharacter R V χ) ∧
    (R.IsInnerType → ∀ {D : Type v} [TopologicalSpace D] (B : TwistedSpace G D), B.IsTopological →
      ∀ (ω : G →* ℂ) (η : centralDual R.complexLieAlgebra),
      (∀ X : R.lieAlgebra, HasDerivAt (fun t : ℝ => ω (R.exp (t • X)))
        (η.val ((1 : ℂ) ⊗ₜ[ℝ] X)) 0) →
      ∀ π : OmegaRepresentation.{u,v,w} B ω, Nontrivial π.ordinary.Space →
        IsAdmissibleLC π.ordinary.action R.maximalCompact →
        ∀ χ, HasGeneralizedInfinitesimalCharacter R π.ordinary χ →
        ∀ (p : D) (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra), IsTwistedDifferential R B p A →
        ∀ H : LieSubalgebra ℂ R.complexLieAlgebra, IsSplitCartan H →
          let ζ := center (enveloping (complex A))
          let P := parameterSet H χ
          let P' := parameterSet H (χ.comp ζ.toAlgHom)
          P.Nonempty ∧ (fun Λ => Λ + η.val.comp H.incl.toLinearMap) '' P = P' ∧
            ∀ T, IsCartanRepresentative H ζ T → (fun Λ => Λ.comp T.toLinearMap) '' P = P')

end Langlands.Endoscopy.Archimedean
