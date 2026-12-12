import Langlands.Analysis.ConvolutionIntegral
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Pushforward of repeated convolution idempotents along ordered products -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.BaseChange

/-- On a compact group, the product of a nonempty string of copies of a
convolution idempotent pushes forward to that idempotent under the ordered product. -/
def CyclicProductIdempotentPushforward (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [SecondCountableTopology K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] : Prop :=
  ∀ (ν : Measure K) [ν.IsHaarMeasure] {l : ℕ}, 0 < l →
    ∀ (f : K → ℂ), Continuous f → Hecke.convolutionIntegral ν f f = f →
      ∀ (q : K → ℂ), Continuous q →
        (∫ x, (∏ i, f (x i)) * q (List.ofFn x).prod ∂Measure.pi (fun _ : Fin l => ν)) =
          ∫ y, f y * q y ∂ν

end Langlands.BaseChange
