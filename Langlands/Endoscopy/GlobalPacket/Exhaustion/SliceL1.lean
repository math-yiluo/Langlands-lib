import Langlands.Endoscopy.GlobalPacket.Exhaustion.CompactSlices
import Mathlib.MeasureTheory.Integral.Prod

/-! # L¹ approximation on a product by slices of a single function -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- A compactly supported continuous function on a product is approximable
in L¹ by sums of products of its own one-coordinate slices. -/
def SliceL1Statement : Prop :=
  CompactSlicesStatement →
  ∀ {X Y : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ]
    [IsFiniteMeasureOnCompacts ν] [SigmaFinite ν]
    (f : X × Y → ℂ), Continuous f → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∃ g ∈ Submodule.span ℂ {g : X × Y → ℂ | ∃ (x : X) (y : Y),
      ∀ p, g p = f (x, p.2) * f (p.1, y)}, Continuous g ∧ HasCompactSupport g ∧
        (∫ p, ‖f p - g p‖ ∂μ.prod ν) < ε

end Langlands.Endoscopy.GlobalPacket.Exhaustion
