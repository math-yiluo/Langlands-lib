import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeTempered

/-!
# Discrete series on the Harris norm-one slice

The comparison uses the norm-one group equivalence and the split-centre character
from the real reductive realization of the Harris similitude group.
-/

noncomputable section

open MeasureTheory
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution

/-- For a Harris representation with a positive split-centre character, discrete series
agrees on the two equivalent norm-one slices under pushforward of the measure. -/
def HarrisSimilitudeDiscreteSeriesStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure (normOne σ))
    {ψ : positiveRealScalars →* ℂˣ},
    (∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) →
    (IsDiscreteSeries (harrisSimilitude D C) (harrisHilbertRepresentation D C P)
      (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) ↔
      P.IsDiscreteSeries μ)

end Langlands.RealReductive.Bridge
