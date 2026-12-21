import Langlands.Representation.Hecke.CentralCharacterTest

/-! # Lifting tests with a fixed central character at a finite place -/

open MeasureTheory Function
open Langlands.Hecke Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The projection in the second reduction of Arthur III, Lemma 7.1.
The compact lift can be taken to vanish wherever the target vanishes,
with exactly the same support modulo the central subgroup. -/
def CentralProjectionStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (Z : Subgroup G) [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]
    (hZ : IsClosed (Z : Set G)) (hcentral : Z ≤ Subgroup.center G)
    (ω : SmoothUnitaryCharacter Z) (dz : Measure Z) [dz.IsHaarMeasure]
    (f : CentralCharacterTest Z ω), ∃ F : SchwartzBruhat G,
      CentralCharacterTest.average ω dz hZ hcentral F = f ∧
      support (F : G → ℂ) ⊆ support (f : G → ℂ) ∧
      CentralCharacterTest.quotientSupport Z F = CentralCharacterTest.quotientSupport Z f

end Langlands.Stabilization.Ordinary.Local
