import Langlands.Endoscopy.LieKernel.CartanSaturationNilpotent

/-! # Volume in transverse coordinates for the adjoint action -/

namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open MeasureTheory LieAlgebra Filter
open scoped NNReal ENNReal _root_.Topology

universe u v

/-- Openness for regular patches and a comparison with additive measure on any
transverse subspace, allowing extra orbit directions in the subspace. -/
def ChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [TopologicalSpace L] [IsModuleTopology F L] [MeasurableSpace L] [BorelSpace L]
    (T : Submodule F L),
    (∀ (B : Set T) (δ : ℝ), Regular T B δ → IsOpen (sat F (T.subtype '' B))) ∧
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (z : L) (P W : Submodule F L),
      P ≤ (ad F L z).range → IsCompl P W →
      ∀ (σ : Measure W) [σ.IsAddHaarMeasure] (U : Set W), U ∈ 𝓝 0 →
        ∃ V : Set W, IsCompact V ∧ IsOpen V ∧ (0 : W) ∈ V ∧ V ⊆ U ∧
        ∃ c : ℝ≥0, 0 < c ∧ ∀ D : Set W, D ⊆ V → IsCompact D →
        ∃ K : Set L, IsCompact K ∧ K ⊆ sat F ((fun w : W => z + w.val) '' D) ∧
          (D ∈ 𝓝 0 → K ∈ 𝓝 z) ∧
          ∀ (B : Set T) (δ : ℝ), Regular T B δ →
            μ (K ∩ sat F (T.subtype '' B)) =
              (c : ℝ≥0∞) * σ {w ∈ D | z + w.val ∈ sat F (T.subtype '' B)}

end Langlands.Endoscopy.LieKernel.CartanSaturation
