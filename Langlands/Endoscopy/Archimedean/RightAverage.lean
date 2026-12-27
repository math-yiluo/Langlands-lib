import Langlands.Endoscopy.Archimedean.TraceOccurrence
import Langlands.Representation.CompactRepresentativeWeights

/-! # Smooth right averages and their two compact type bounds -/

noncomputable section
open MeasureTheory Langlands.RealReductive Langlands.CompactRepresentativeWeights

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v d

/-- Right averaging by a continuous left finite weight on the Cartan maximal compact
preserves each left type bound and imposes a uniform finite right type bound. -/
def RightAverageStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
    (δ : X) (ν : Measure R.maximalCompact) [ν.IsHaarMeasure]
    (a : C(R.maximalCompact, ℂ)), a ∈ finiteWeights →
    let A := Tests.smooth R B hB δ
    ∃ (Λ : Finset A.Types) (P : A.test →ₗ[ℂ] A.test), ∀ f : A.test,
      (∀ x, (P f).val x = ∫ k : R.maximalCompact, a k * f.val (B.right x k.val) ∂ν) ∧
      (P f).val ∈ A.rightPart Λ ∧
      ∀ Ω : Set A.Types, f.val ∈ typeSum A.left Ω → (P f).val ∈ typeSum A.left Ω

end Langlands.Endoscopy.Archimedean.CompactTransfer
