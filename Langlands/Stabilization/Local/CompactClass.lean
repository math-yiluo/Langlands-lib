import Langlands.Stabilization.Local.OrbitalExtension

/-! # Almost compact orbital classes supported on finitely many heights (MW VIII.4.2) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.OrbitalChart
open HarmonicAnalysis Endoscopy.SimultaneousTransfer HeightChart

universe u v w

/-- An almost compact orbital class whose orbital values vanish at every height
outside a finite set `S` is the compact class `Σ_{y ∈ S} component y x`; the image
of the compact classes consists exactly of the almost compact classes whose
orbital values vanish outside some finite set of heights. -/
def CompactClassStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w} (O : OrbitalChart D ι),
    (∀ (x : O.almost.Q) (S : Finset B), (∀ i : ι, O.ht i ∉ S → O.almost.eval i x = 0) →
      x = O.ofCompact (∑ y ∈ S, O.component y x)) ∧
    ∀ x : O.almost.Q, x ∈ LinearMap.range O.ofCompact ↔
      ∃ S : Finset B, ∀ i : ι, O.ht i ∉ S → O.almost.eval i x = 0

end Langlands.Stabilization.Local.OrbitalChart
