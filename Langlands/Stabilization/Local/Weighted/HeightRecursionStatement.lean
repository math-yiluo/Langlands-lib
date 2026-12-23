import Langlands.Stabilization.Local.Weighted.HeightRecursion

/-! # Descent and height localization of the recursive weighted integrals -/

open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w a b r

/-- MW II.1.6 and II.1.7(1), conditional on the two conjugation formulas,
orbital density and the input multiplier laws. -/
def HeightRecursionLaws : Prop :=
  ∀ {ι : Type a} [PartialOrder ι] [Fintype ι] (C : ι → LeviChart.{u,v,w})
    {V : Type b} [AddCommGroup V] [Module ℂ V]
    (J : ∀ i, V →ₗ[ℂ] Distribution (C i).G)
    (φ : ∀ l i, SchwartzBruhat (C i).G →ₗ[ℂ] (C l).orb.almost.Q)
    {Y : ι → Type r} (δ : ∀ i, Y i → Module.End ℂ (SchwartzBruhat (C i).G))
    (q : ∀ i, Y i → ∀ k, SchwartzBruhat (C i).G →ₗ[ℂ] SchwartzBruhat (C k).G)
    (S : Set V) (h : ∀ i, V → (C i).A) (p : ∀ l i, (C l).A → (C i).A),
    WeightedConjugation C J φ δ q → WeightedHeights C J φ S h p →
    ∃ I, (∀ i, WeightedRow C J φ I i) ∧
      (∀ I', (∀ i, WeightedRow C J φ I' i) → I' = I) ∧
      ∀ i γ, γ ∈ S →
        (∀ x, I i γ x = I i γ ((C i).orb.ofCompact ((C i).orb.component (h i γ) x))) ∧
        ∀ f b, I i γ ((C i).orb.ofCompact ((C i).orb.compact.classOf
          ((C i).height.compactCut b f))) =
          b (h i γ) * I i γ ((C i).orb.ofCompact ((C i).orb.compact.classOf f))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.HeightRecursionLaws
