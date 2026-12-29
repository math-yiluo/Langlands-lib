import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Volume of a saturated open set of Cartan parameters -/

namespace Langlands.Endoscopy.LieKernel

open Weighted MeasureTheory LieAlgebra
open scoped NNReal ENNReal

universe u v

/-- In a compact set, the additive volume swept out by Lie automorphisms fixing the
centre is bounded by a constant times the half-discriminant times the parameter volume.
The parameters range in an open part of an abelian subspace on which the kernel of
the adjoint map is exactly that subspace and the half-discriminant is constant positive. -/
def CartanSaturationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [HasCentralRadical F L] [TopologicalSpace L] [IsModuleTopology F L]
    [MeasurableSpace L] [BorelSpace L]
    (T : Submodule F L), (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0) →
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure]
      (K : Set L), IsCompact K → ∃ C : ℝ≥0, ∀ (B : Set T), IsOpen B →
      ∀ δ : ℝ, 0 < δ →
        (∀ y ∈ B, LinearMap.ker (ad F L y.val) = T ∧ lieDiscriminantFactor F y.val = δ) →
        μ (K ∩ {z | ∃ y ∈ B, ∃ e : L ≃ₗ⁅F⁆ L,
          (∀ c ∈ LieAlgebra.center F L, e c = c) ∧ e y.val = z}) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B

end Langlands.Endoscopy.LieKernel
