import Langlands.Representation.MatrixCoefficient.CentralLocallyConstantL2
import Langlands.Representation.MatrixCoefficient.CentralL2SmoothVectorsStatement

/-! # Local constancy and the smooth part of central L² -/

noncomputable section

open MeasureTheory

namespace Langlands.Renard.CompactRepresentation

open Induction

universe u

/-- A dense equivariant realization of the locally constant model with the
quotient L² norm, extending the canonical map on the smooth model. -/
def IsCentralL2Realization {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : Subgroup.center G →* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (T : (centralLocallyConstantL2Representation χ hχ μ).IntertwiningMap
      (centralL2Form χ hχ μ).completedRepresentation) : Prop :=
  Function.Injective T ∧ DenseRange T ∧
  (∀ f, ‖T f‖ ^ 2 = ∫ q, (centralCovariantNorm χ hχ f.val q) ^ 2 ∂μ) ∧
  ∀ v, T (centralL2ToLocallyConstant χ hχ μ v) = (centralL2Form χ hχ μ).toHilbert v

/-- Comparison for the literal definition in Renard IV.3.1. The corrected
smooth-vector assertion requires a single open subgroup for the whole function. -/
def CentralL2ComparisonStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (χ : Subgroup.center G →* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
    let b := centralL2Form χ hχ μ
    let i := centralL2ToLocallyConstant χ hχ μ
    ∃ T : (centralLocallyConstantL2Representation χ hχ μ).IntertwiningMap
        b.completedRepresentation,
      IsCentralL2Realization χ hχ μ T ∧
      (∀ f h, T f = T h ↔ centralCovariantNorm χ hχ (f.val - h.val) =ᵐ[μ] 0) ∧
      (∀ f, (∃ v, i v = f) ↔
        ∃ K : OpenSubgroup G, ∀ k : K, ∀ x : G, f.val.val (x * (k : G)) = f.val.val x) ∧
      (∀ f, T f ∈ smoothVectors b.completedRepresentation ↔ ∃ v, i v = f) ∧
      ∀ w, w ∈ smoothVectors b.completedRepresentation ↔
        ∃ f, T f = w ∧ ∃ K : OpenSubgroup G, ∀ k : K, ∀ x : G,
          f.val.val (x * (k : G)) = f.val.val x

end Langlands.Renard.CompactRepresentation
