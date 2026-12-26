import Langlands.Endoscopy.Tempered.OrbitMatchingStatement
import Langlands.Representation.Hecke.TestFunction

/-! # Testing a finite combination of orbital rows on compact open sets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction
open scoped _root_.Topology

universe g y i

/-- At each term representative, the weighted sum vanishes on the indicator
of some compact open neighborhood missing every other orbit in the family. -/
def RowChecks {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] {I : Type i} [Fintype I]
    (R : I → OrbitRow μ Y) (a : I → ℂ) : Prop :=
  ∀ i k, ∃ (U : Set Y) (ho : IsClopen U) (hc : IsCompact U), ((R i).term k).x ∈ U ∧
    (∀ j l, ((R i).term k).x ∉ orbit G ((R j).term l).x → Disjoint U (orbit G ((R j).term l).x)) ∧
    ∑ j, a j * (R j).value (Hecke.TestFunction.characteristic ho hc) = 0

/-- The finite checks imply cancellation on all tests. For closed orbits the
required neighborhoods can be chosen inside arbitrary prescribed ones. -/
def RowChecksStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {I : Type i} [Fintype I] (R : I → OrbitRow μ Y) (a : I → ℂ),
    (RowChecks R a → ∀ φ, ∑ i, a i * (R i).value φ = 0) ∧
    ((∀ i k, IsClosed (orbit G ((R i).term k).x)) →
      (∀ i k, ∀ V ∈ 𝓝 ((R i).term k).x, ∃ U : Set Y, U ⊆ V ∧ IsClopen U ∧ IsCompact U ∧
        ((R i).term k).x ∈ U ∧ ∀ j l, ((R i).term k).x ∉ orbit G ((R j).term l).x →
          Disjoint U (orbit G ((R j).term l).x)) ∧
      (RowChecks R a ↔ ∀ φ, ∑ i, a i * (R i).value φ = 0))

end Langlands.Endoscopy.Generic
