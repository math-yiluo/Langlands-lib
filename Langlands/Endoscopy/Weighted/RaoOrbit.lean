import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Mathlib.MeasureTheory.Group.ModularCharacter

/-! # Compact averaging of a relatively invariant unipotent measure -/

noncomputable section
open MeasureTheory Topology Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Relative invariance before averaging. Right conjugation pushes the
measure forward by the modular character of the parabolic. -/
def OrbitCovariance {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] {Y : Type z} [MeasurableSpace Y] (C : TwistedSpace M Y)
    (Q : Subgroup M) (hQ : IsClosed (Q : Set M)) (σ : Measure Y) : Prop :=
  letI : LocallyCompactSpace Q := hQ.locallyCompactSpace
  ∀ q : Q, σ.map (C.conj q.val) = (Measure.modularCharacter q : ℝ≥0∞) • σ

/-- Determine the scale of the compact average from the specified Haar
measures on the group and the full stabilizer of the orbit point. -/
def RaoOrbitStatement : Prop :=
  ∀ {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (C : TwistedSpace M Y), C.IsTopological → ∀ (p : Y) {A : Subgroup M}, A = C.centralizer p →
    ∀ {dm : Measure M} [dm.IsHaarMeasure] [dm.IsMulRightInvariant] (m : OrbitMeasure dm A)
      (Q L : Subgroup M) (hQ : IsClosed (Q : Set M)), IsCompact (L : Set M) →
    (∀ g : M, ∃ q ∈ Q, ∃ l ∈ L, q * l = g) → ∀ (dl : Measure L) [dl.IsHaarMeasure]
      {E : Type t} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
      (ν : Measure E) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν], ν ≠ 0 →
    ∀ ξ : E → Y, IsClosedEmbedding ξ → (∀ᵐ x ∂ν, ∃ a : M, C.conj a p = ξ x) →
      OrbitCovariance C Q hQ (ν.map ξ) →
      ∃ (r : E → M) (c : ℝ), Measurable r ∧ (∀ᵐ x ∂ν, C.conj (r x) p = ξ x) ∧ 0 < c ∧
        MeasurePreserving (fun z : E × L => leftQuotientMap A (r z.1 * z.2.val))
          (ν.prod (ENNReal.ofReal c • dl)) m.ν

end Langlands.Endoscopy.Weighted.Unramified
