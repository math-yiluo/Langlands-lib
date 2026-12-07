import Langlands.Shimura.PEL.HarrisNormOneCoefficientOrbitalVanishing

/-! # Orbital density of a discrete-series coefficient from its vanishing form -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The vanishing form `HarrisNormOneCoefficientOrbitalVanishingStatement` implies the
closure-of-span form `HarrisNormOneCoefficientDensityStatement`: in the space of complex
functions on the family of the coefficient and the centrally covariant compact tests, with
the product topology, the vector of regular orbital integrals lies in the closure of the
span of the regular tempered character pairings. -/
def HarrisNormOneCoefficientDensityReductionStatement : Prop :=
  HarrisNormOneCoefficientOrbitalVanishingStatement.{u,v,w,h} D C →
    HarrisNormOneCoefficientDensityStatement.{u,v,w,h} D C

end Langlands.Shimura.KottwitzReal
