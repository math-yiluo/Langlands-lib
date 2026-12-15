import Langlands.Shimura.PEL.HarrisNormOneCoefficientDensityReduction
import Langlands.Shimura.PEL.HarrisNormOneCoefficientOrbitalVanishingProof

/-! # Pointwise density of tempered character pairings for the Harris norm-one coefficient -/

open Algebra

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

/-- Regular orbital evaluation on the normalized inverse coefficient and centrally covariant
compact tests belongs to the pointwise closure of the span of tempered character pairings. -/
theorem harrisNormOneCoefficientDensity :
    HarrisNormOneCoefficientDensityStatement.{u, v, w, h} D C :=
  harrisNormOneCoefficientDensity_of_orbitalVanishing D C
    (harrisNormOneCoefficientOrbitalVanishing.{u, v, w, h} D C)

end Langlands.Shimura.KottwitzReal
