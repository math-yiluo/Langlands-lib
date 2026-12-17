import Langlands.Ngo.Counting.TwistedLocus
import Langlands.Analysis.Local.CompactOpenIndexHaarStatement
import Mathlib.MeasureTheory.Measure.Real

/-! # Rational components and the change of integral subgroup -/

namespace Langlands.Ngo.Counting

open MeasureTheory MulAction TwistedCoset

universe u v w t

/-- Descend the geometric kernel of `q` along the quotient `φ` and compute
its contribution to the Haar volume on the rational stabilizer. -/
def ComponentVolumeStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (X : Type v) [MulAction G X] (x : X)
    (P : Type w) [CommGroup P] (s : P ≃* P) (φ : stabilizer G x →* P),
    Function.Surjective φ →
    (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
    (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
    ∀ (C : Type t) [Group C] (q : P →* C),
    let H := stabilizer (rational σ) x
    let f := φ.comp (includeStabilizer σ x)
    let N := f.ker
    let B := (q.comp f).ker
    (∃ e : (B ⧸ N.subgroupOf B) ≃ FixedKernel q s,
      ∀ b : B, (e (QuotientGroup.mk b)).val = f b.val) ∧
    N.relIndex B = Nat.card (FixedKernel q s) ∧
    ∀ [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
      (dt : Measure H) [dt.IsHaarMeasure], IsOpen (N : Set H) → IsCompact (B : Set H) →
      Finite (FixedKernel q s) ∧
        (Nat.card (FixedKernel q s) : ℝ) * dt.real (N : Set H) = dt.real (B : Set H)

end Langlands.Ngo.Counting
