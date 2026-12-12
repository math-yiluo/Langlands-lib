import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura.ClozelRealPlace MeasureTheory

universe u v

def ClozelTraceScalingStatement : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (action : X → V →L[ℂ] V) (μ : Measure X)
    (f : X → ℂ) (B : V →L[ℂ] V) (t a b : ℂ),
    HasTrace action μ f B t → HasTrace action μ (fun x => a * f x) (b • B) (a * b * t)

end Langlands.RealReductive.Bridge
