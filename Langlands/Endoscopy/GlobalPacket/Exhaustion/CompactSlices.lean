import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Uniform approximation by products of slices with one L² coordinate -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- Keep both factors in the original slice spaces. The norm in the outer
coordinate is uniform, and the inner coordinate uses the given finite measure. -/
def CompactSlicesStatement : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(Y, C(X, ℂ))) (F : C(Y, Lp ℂ 2 μ)),
    (∀ y, F y = ContinuousMap.toLp 2 μ ℂ (f y)) →
    F ∈ (Submodule.span ℂ {g : C(Y, Lp ℂ 2 μ) | ∃ (x : X) (a : Y),
      ∀ y, g y = f y x • F a}).topologicalClosure

end Langlands.Endoscopy.GlobalPacket.Exhaustion
