import Langlands.Endoscopy.Generic.CompactFiber

/-! # A moving-coordinate box in twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter
open scoped _root_.Topology
universe g h m

/-- Prescribe the moving support of the push and retain the original
fixed-group test there, up to a nonzero factor. -/
def TwistedBoxStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    {M : Type m} [TopologicalSpace M] [Zero M]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (θ : MulAut G) (ι : H →* G) (V : Set H) (δ : ℝ)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (g : M → G) (r : OpenPartialHomeomorph (M × H) G),
    TwistedFibers ν θ ι V δ P → δ ≠ 0 → Function.Injective ι → (∀ j, θ (ι j) = ι j) →
    (0,1) ∈ r.source → (∀ p ∈ r.source, r p = g p.1 * ι p.2) →
    (∃ U ∈ 𝓝 (0 : M), Set.InjOn (fun x => g x * (θ (g x))⁻¹) U) →
    ∃ W ∈ 𝓝 (0 : M), ∀ A : Set M, A.Nonempty → IsCompact A → IsOpen A → A ⊆ W →
      ∀ b : SchwartzBruhat H, ∃ (u : SchwartzBruhat G) (c : ℂ),
        Distribution.ofMeasure μ u = 1 ∧ c ≠ 0 ∧
        (∀ y ∈ Function.support (P u b), ∃ x ∈ A, ∃ h ∈ Function.support b,
          g x * ι h * (θ (g x))⁻¹ = y) ∧
        ∀ x ∈ A, ∀ h ∈ V, P u b (g x * ι h * (θ (g x))⁻¹) = c * b h

end Langlands.Endoscopy.Generic
