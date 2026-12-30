import Langlands.Endoscopy.Tempered.ProjectedOrbitsStatement

/-! # Matching after independent projections on an endoscopic product -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered Tempered.Simultaneous HarmonicAnalysis MeasureTheory ClassicalPacket

universe g h i

/-- Simultaneous covariance of the group orbital sums defining matching.
The two target actions may correspond to different source actions. -/
def ProjectedRows {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H K : Type h} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup (H × K)] [T2Space (H × K)] [LocallyCompactSpace (H × K)]
    [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (H × K)) [ν.IsHaarMeasure]
    (C : G ≃ₜ* G) (c : H ≃ₜ* H) (d : K ≃ₜ* K)
    (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop) : Prop :=
  ∃ (I : Type i) (A : I → Orbits (smoothSpace μ)) (B : I → Orbits (smoothSpace ν))
    (a b : G ≃ₜ* G),
    (∀ f s, M f s ↔ ∀ j, (A j).raw f = (B j).raw s) ∧
    ((a = C ∧ (b = C ∨ b = .refl _)) ∨ (a = .refl _ ∧ b = C)) ∧
    CovariantOrbits A B a (productAut c (.refl _)) ∧
    CovariantOrbits A B b (productAut (.refl _) d)

/-- Connected matching descends to the outer averages in the three packet charts. -/
def ProjectedMatchingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H K : Type h} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup (H × K)] [T2Space (H × K)] [LocallyCompactSpace (H × K)]
    [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (H × K)) [ν.IsHaarMeasure]
    (C : G ≃ₜ* G) (c : H ≃ₜ* H) (d : K ≃ₜ* K)
    (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop),
    Function.Involutive C → ProjectedRows.{g,h,i} μ ν C c d M →
    ∀ f s, M f s → M (outerAverage C f) (TablePlace.projectPair c d s)

end Langlands.Endoscopy.Generic
