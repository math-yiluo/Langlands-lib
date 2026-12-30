import Langlands.Endoscopy.LieKernel.CartanSaturationNilpotent

/-! # A transverse volume comparison for Cartan saturations -/

namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open MeasureTheory

universe u v

/-- A transverse chart compares additive volumes on the Lie algebra and the
slice for the saturation under Lie automorphisms fixing the centre. -/
def SliceChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [TopologicalSpace L] [IsModuleTopology F L] [MeasurableSpace L] [BorelSpace L]
    (T : Submodule F L) (μ : Measure L) [μ.IsAddHaarMeasure], SliceChart T μ

end Langlands.Endoscopy.LieKernel.CartanSaturation
