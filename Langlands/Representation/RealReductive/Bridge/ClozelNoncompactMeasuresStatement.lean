import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryDiscreteSeries
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Transport of orbital measures and traces for U(n−1,1) -/

namespace Langlands.RealReductive.Bridge

open MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped Langlands.RealReductive

set_option autoImplicit false
attribute [local instance] complexGroup_borelSpace
attribute [local instance high] ClozelRealPlace.quotientMeasurableSpace

/-- Pushing the ambient measure to the zero group preserves the Haar property
and traces, and transports every orbit datum preserving mass and integrals. -/
def ClozelNoncompactMeasuresStatement : Prop :=
  ∀ n : ℕ,
    let σ := noncompactInvolution n
    let R := clozelNoncompactUnitary n
    let e := clozelNoncompactUnitaryZeroGroupEquiv n
    ∀ μ : Measure σ.unitary, μ.IsHaarMeasure →
      (μ.map e).IsHaarMeasure ∧
      (∀ (P : NoncompactRepresentation n) (f : σ.unitary → ℂ) (t : ℂ),
        HasTraceOn P.action R.zeroGroup (μ.map e) f t ↔ HasTrace P.action μ f 1 t) ∧
      ∀ (γ : σ.unitary) (c : ℝ) (O : ClozelRealPlace.OrbitMeasures μ
        (twistedCentralizer (MonoidHom.id σ.unitary) γ)
        (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
        (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
        ∃ m : OrbitalMeasureData (R := R) (μ.map e) (e γ),
          m.centralizer Set.univ = O.centralizer Set.univ ∧
          ∀ f : σ.unitary → ℂ, orbitalIntegralOn m (fun x => f x) = orbitalIntegral γ O.quotient f

end Langlands.RealReductive.Bridge
