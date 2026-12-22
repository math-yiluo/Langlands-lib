import Langlands.Endoscopy.Classification.LocalPackets

/-! # Tempered irreducibles and their invariant positive forms -/

namespace Langlands.Endoscopy.Classification
open MeasureTheory

universe g r

/-- Unitarizability from the analytic tempered condition, with left Haar
measure on the central quotient. The second assertion specializes to the
irreducible models used by the local packets. -/
def TemperedFormsStatement : Prop :=
  (∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
      (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
      {V : Type r} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      ρ.IsIrreducible → IsTemperedModCenter ρ μ → IsUnitarizable ρ) ∧
  ∀ (H : LocalGroup.{g}) (c : H.Irr.{g,r}), H.Tempered c → H.Unitary c

end Langlands.Endoscopy.Classification
