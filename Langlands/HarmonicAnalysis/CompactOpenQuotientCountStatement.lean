import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Counting finite sets of cosets under a Haar scaling
-/

open MeasureTheory
open scoped ENNReal

namespace Langlands.HarmonicAnalysis

variable {U : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [MeasurableSpace U] [BorelSpace U]

/-- A homeomorphism scaling Haar measure scales the cardinalities of finite unions of
cosets of a fixed compact open subgroup whenever its inverse image is also a union of
such cosets. -/
def CompactOpenQuotientCountFormula (J : Subgroup U) (μ : Measure U) : Prop :=
  IsOpen (J : Set U) → IsCompact (J : Set U) → μ.IsHaarMeasure →
    ∀ (e : U ≃ₜ U) (c : ℝ≥0∞), Measure.map e μ = c • μ →
      ∀ (A B : Set (U ⧸ J)), A.Finite →
        e ⁻¹' (QuotientGroup.mk ⁻¹' A) = QuotientGroup.mk ⁻¹' B →
          B.Finite ∧ (B.ncard : ℝ≥0∞) = c * (A.ncard : ℝ≥0∞)

/-- A homeomorphism scaling Haar measure scales the cardinalities of finite unions of
cosets of a fixed compact open subgroup whenever its inverse image is also a union of
such cosets. -/
def CompactOpenQuotientCountStatement {U : Type*} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
    (J : Subgroup U) (μ : Measure U) : Prop :=
  CompactOpenQuotientCountFormula J μ

end Langlands.HarmonicAnalysis
