import Langlands.Endoscopy.Generic.RowChecks
import Langlands.Endoscopy.Tempered.FrameMassStatement

/-! # Finite orbit equations with different stabilizer normalizations -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction Filter
open scoped _root_.Topology Classical

universe g y i b

/-- On closed orbits, if the mass coefficients of terms on the same
orbit are measured in conjugate local frames, the indicator conditions
are equivalent to cancellation of the weights divided by those masses. -/
def FrameRowChecksStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {I : Type i} [Fintype I] (R : I → OrbitRow μ Y) (a : I → ℂ)
    (r : (Σ i, Fin (R i).count) → ℂ),
    let W := Σ i, Fin (R i).count
    let A : W → OrbitTerm μ Y := fun w => (R w.1).term w.2
    let p := fun w => orbit G (A w).x
    (∀ w, IsClosed (p w)) → (∀ w, r w ≠ 0) →
    (∀ w v, p w = p v →
      ∃ (h : G) (V : Type b) (_ : Zero V) (_ : TopologicalSpace V) (_ : T2Space V)
        (_ : LocallyCompactSpace V) (_ : TotallyDisconnectedSpace V) (_ : MeasurableSpace V)
        (e e' : Y → G) (C C' : V → Y) (db : Measure V) (_ : db.IsOpenPosMeasure)
        (_ : IsFiniteMeasureOnCompacts db),
        (A w).x = h⁻¹ • (A v).x ∧ (∀ᶠ z in 𝓝 (0 : V), h * e (C z) * h⁻¹ = e' (C' z)) ∧
        (A w).FrameMass e C db (r w) ∧ (A v).FrameMass e' C' db (r v)) →
    (RowChecks R a ↔ ∀ v, ∑ w with p w = p v, a w.1 * (A w).weight / r w = 0)

end Langlands.Endoscopy.Generic
