import Langlands.Endoscopy.Archimedean.EllipticInductionBlock
import Langlands.Endoscopy.Archimedean.TwistedTraceCenter

/-! # The infinitesimal character decomposition of elliptic traces -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

namespace EllipticTrace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  (P₀ : ParabolicPair R) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (μ : Measure G)
  (S : Set (NormalizerLift.{u,v,w} B ω))

/-- Linear functionals on the twisted test space. -/
abbrev Functional (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X) :=
  OmegaRepresentation.tests R B →ₗ[ℂ] ℂ

/-- The character of the model at the untwisted value of its parameter. -/
def Realizes {P₀ : ParabolicPair R} {θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
    {p : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p)
    (Θ : Functional R B) : Prop :=
  ∀ x, ∀ f : OmegaRepresentation.tests R B, M.T.extend.HasTrace x μ f.val (Θ f)

/-- The algebraic span over all realizations of lifts in `S`. -/
def space : Submodule ℂ (Functional R B) :=
  Submodule.span ℂ {Θ | ∃ p ∈ S, ∃ M : EllipticRealization P₀ θ p, Realizes μ M Θ}

/-- The same span restricted by the ordinary infinitesimal character. -/
def block (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Submodule ℂ (Functional R B) :=
  Submodule.span ℂ {Θ | ∃ p ∈ S, ∃ M : EllipticRealization P₀ θ p,
    CommonInfinitesimalCharacter R M.T.extend.ordinary χ ∧ Realizes μ M Θ}

end EllipticTrace

open EllipticTrace in
/-- Elliptic character spans are algebraic direct sums of central eigenspaces.
A central derivative can prescribe the multipliers on any finite list of blocks. -/
def EllipticCharacterBlocksStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}, R.IsInnerType →
    ∀ (P₀ : ParabolicPair R) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} (S : Set (NormalizerLift.{u,v,w} B ω)),
    let E := block P₀ θ μ S
    (∀ p ∈ S, ∀ M : EllipticRealization P₀ θ p,
      ∃! Θ, Realizes μ M Θ ∧ OmegaRepresentation.IsTestDistribution R B Θ) ∧
    (⨆ χ, E χ) = space P₀ θ μ S ∧ iSupIndep E ∧
    ∀ D, IsTwistedCentralTest R B D →
      (∀ χ, ∀ Θ ∈ E χ, ∀ z f, Θ (D z f) = χ z * Θ f) ∧
      ∀ (s : Finset (R.envelopingCenter →ₐ[ℂ] ℂ)) (c : (R.envelopingCenter →ₐ[ℂ] ℂ) → ℂ),
        ∃ z, ∀ χ ∈ s, ∀ Θ ∈ E χ, ∀ f, Θ (D z f) = c χ * Θ f

end Langlands.Endoscopy.Archimedean
