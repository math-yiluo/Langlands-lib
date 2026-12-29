import Langlands.Endoscopy.Archimedean.OmegaCharacter
import Langlands.Endoscopy.Archimedean.PrimarySpectralCharacter
import Langlands.Endoscopy.Archimedean.TwistedCentralTest

/-! # Unitary twisted characters as eigendistributions -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

/-- For a finite-length admissible omega-representation with unitary ordinary
part the twisted character exists. A common infinitesimal character of the
ordinary constituents is its eigencharacter for the transpose action. -/
def TwistedTraceCenterStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} (π : OmegaRepresentation.{u,v,w} B ω),
    π.AdmissibleFinite R → π.ordinary.IsUnitary →
    ∃! Θ : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ,
      (∀ p, ∀ f : OmegaRepresentation.tests R B, ∀ c, π.HasTrace p μ f.val c ↔ Θ f = c) ∧
      OmegaRepresentation.IsTestDistribution R B Θ ∧
      (∀ g, ∀ f : OmegaRepresentation.tests R B, ∃ f' : OmegaRepresentation.tests R B,
        (∀ x, f'.val x = f.val (B.conj g x)) ∧ Θ f' = ω g⁻¹ * Θ f) ∧
      ∀ χ, CommonInfinitesimalCharacter R π.ordinary χ →
        ∀ D, IsTwistedCentralTest R B D → ∀ z f, Θ (D z f) = χ z * Θ f

end Langlands.Endoscopy.Archimedean
