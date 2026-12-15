import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientOrbitalVanishingReduction
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneProof

/-! # Orbital vanishing for the Harris norm-one coefficient and compact tests -/

open Algebra Langlands.RealReductive

set_option autoImplicit false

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

/-- On the Harris norm-one group, vanishing of the tempered character pairings of a
finite combination of the coefficient and tests implies vanishing of its regular orbital integrals. -/
theorem harrisNormOneCoefficientOrbitalVanishing :
    HarrisNormOneCoefficientOrbitalVanishingStatement.{u, v, w, h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  exact Bridge.harrisNormOneCoefficientOrbitalVanishingReduction D C
    (discreteSeriesCoefficientOrbitalDensityRankOne.{w, w, h, h} (harrisSimilitude D C))

end Langlands.Shimura.KottwitzReal
