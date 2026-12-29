import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Langlands.Endoscopy.LieTrace.NormalSlice
import Langlands.Endoscopy.LieTrace.IntegralSl2Weights
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Nilpotent descent for the volume of Cartan saturations -/

namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open Weighted MeasureTheory LieAlgebra Filter
open scoped NNReal ENNReal _root_.Topology

universe u v

variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]

/-- Saturation under Lie automorphisms that fix the centre pointwise. -/
def sat (F : Type u) [Field F] {L : Type v} [LieRing L] [LieAlgebra F L] (S : Set L) : Set L :=
  {z | ∃ y ∈ S, ∃ e : L ≃ₗ⁅F⁆ L, (∀ c ∈ LieAlgebra.center F L, e c = c) ∧ e y = z}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [FiniteDimensional F L] [TopologicalSpace L] [IsModuleTopology F L]
  [MeasurableSpace L] [BorelSpace L]

/-- The parameter set lies in one positive level of the half-discriminant,
with a fixed adjoint kernel. -/
def Regular (T : Submodule F L) (B : Set T) (δ : ℝ) : Prop :=
  IsOpen B ∧ 0 < δ ∧ ∀ y ∈ B, LinearMap.ker (ad F L y.val) = T ∧
    lieDiscriminantFactor F y.val = δ

/-- Uniformity on the ambient set `K` over all admissible parameter sets. -/
def Bound (T : Submodule F L) (μ : Measure L) (ν : Measure T) (K : Set L) : Prop :=
  ∃ C : ℝ≥0, ∀ (B : Set T) (δ : ℝ), Regular T B δ →
    μ (K ∩ sat F (T.subtype '' B)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B

/-- Product chart comparison on a transverse space. The orbit box and
normalization are uniform for all compact subsets of the chosen slice box. -/
def SliceChart (T : Submodule F L) (μ : Measure L) : Prop :=
  ∀ (z : L) (W : Submodule F L), IsCompl (ad F L z).range W →
    ∀ (σ : Measure W) [σ.IsAddHaarMeasure] (U : Set W), U ∈ 𝓝 0 →
      ∃ V : Set W, IsCompact V ∧ IsOpen V ∧ (0 : W) ∈ V ∧ V ⊆ U ∧
      ∃ c : ℝ≥0, 0 < c ∧ ∀ D : Set W, D ⊆ V → IsCompact D →
      ∃ K : Set L, IsCompact K ∧ K ⊆ sat F ((fun w : W => z + w.val) '' D) ∧
        (D ∈ 𝓝 0 → K ∈ 𝓝 z) ∧
        ∀ (B : Set T) (δ : ℝ), Regular T B δ →
          μ (K ∩ sat F (T.subtype '' B)) =
            (c : ℝ≥0∞) * σ {w ∈ D | z + w.val ∈ sat F (T.subtype '' B)}

/-- For a Killing algebra it suffices to control the points with nonnilpotent
adjoint, provided that transverse charts compare the two additive volumes. -/
def NilpotentDescentStatement : Prop :=
  LieTrace.NormalSliceStatement.{u,v} → LieTrace.IntegralSl2WeightsStatement.{u,v} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] [TopologicalSpace L] [IsModuleTopology F L]
    [MeasurableSpace L] [BorelSpace L]
    (T : Submodule F L), (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0) →
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure],
    SliceChart T μ →
    (∀ z : L, ¬ IsNilpotent (ad F L z) → ∃ K ∈ 𝓝 z, Bound T μ ν K) →
    ∀ z : L, ∃ K ∈ 𝓝 z, Bound T μ ν K

end Langlands.Endoscopy.LieKernel.CartanSaturation
