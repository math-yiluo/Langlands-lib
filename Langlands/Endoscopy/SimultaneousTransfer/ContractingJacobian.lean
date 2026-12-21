import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral

open Filter Topology MeasureTheory
open scoped NNReal

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

universe u v w z

/-- Contraction of the twisted action at a single Levi representative suffices for
unimodularity of the radical and the normalized Jacobian on the entire Levi orbit. -/
def ContractingJacobianStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C) (p : Y)
    (V : OpenSubgroup P.U), IsCompact (V : Set P.U) →
    (∀ u ∈ V, P.adU p u ∈ V) → (∀ u, Tendsto (fun n : ℕ => (P.adU p)^[n] u) atTop (𝓝 1)) →
    P.du.IsMulRightInvariant ∧ P.Jacobian p (P.root p ^ 2)⁻¹

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
