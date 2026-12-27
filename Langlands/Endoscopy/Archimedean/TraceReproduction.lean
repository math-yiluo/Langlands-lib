import Langlands.Endoscopy.Archimedean.TraceOccurrence

/-! # A simultaneous right type bound preserving twisted traces -/

noncomputable section
open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w d

/-- Replace all smooth tests with prescribed left types by tests with a common
right type bound, preserving those left types and every existing twisted trace. -/
def TraceReproductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
    (δ : X) (ω : G →* ℂ), Continuous ω → ∀ Ω : Finset (KType R.maximalCompact),
    let A := Tests.smooth R B hB δ
    ∃ (Λ : Finset A.Types) (P : A.test →ₗ[ℂ] A.test), ∀ f : A.test,
      f.val ∈ A.leftPart Ω → (P f).val ∈ A.leftPart Ω ∧ (P f).val ∈ A.rightPart Λ ∧
      ∀ (π : OmegaRepresentation.{u,v,w} B ω) (μ : Measure G) [μ.IsHaarMeasure]
        (x : X) (c : ℂ), π.HasTrace x μ f.val c → π.HasTrace x μ (P f).val c

end Langlands.Endoscopy.Archimedean.CompactTransfer
