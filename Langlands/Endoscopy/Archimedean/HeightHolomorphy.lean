import Langlands.Endoscopy.Archimedean.EllipticRealization

/-! # Holomorphic dependence of distribution characters on height twists -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w

/-- The untwisted distribution character gives entire traces of the complex twists.
The derivative in a direction is the twisted trace with one height factor. -/
def HeightHolomorphyStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {n : ℕ} (H : Height B n),
    (∀ [Nonempty X] (π : OmegaRepresentation.{u,v,w} B ω)
      (T : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ),
      OmegaRepresentation.IsTestDistribution R B T →
      (∀ δ (f : OmegaRepresentation.tests R B), π.HasTrace δ dg f.val (T f)) →
      ∀ f : OmegaRepresentation.tests R B, ∃! F : PW.Parameter n → ℂ,
        (∀ z δ, (π.modify (H.twist ω z)).HasTrace δ dg f.val (F z)) ∧
        Differentiable ℂ F ∧ ∀ v : PW.Parameter n, ∃ g : OmegaRepresentation.tests R B,
          (∀ γ, g.val γ = (∑ i, v i * H.space γ i) * f.val γ) ∧
          ∀ z δ, (π.modify (H.twist ω z)).HasTrace δ dg g.val (fderiv ℂ F z v)) ∧
    ∀ {P₀ : ParabolicPair R} {θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
      {p : NormalizerLift.{u,v,w} B ω} (M : EllipticRealization P₀ θ p) (D),
      M.IsCharacterFamily dg H D →
      ∀ f : OmegaRepresentation.tests R B, Differentiable ℂ (fun z => D z f)

end Langlands.Endoscopy.Archimedean
