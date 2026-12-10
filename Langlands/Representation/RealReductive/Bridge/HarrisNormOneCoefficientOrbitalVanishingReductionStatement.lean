import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneStatement
import Langlands.Representation.RealReductive.Instances.Similitude
import Langlands.Shimura.PEL.HarrisNormOneCoefficientOrbitalVanishing

/-!
# Reduction of Harris orbital vanishing to orbital density in split rank at most one

The Harris statement `HarrisNormOneCoefficientOrbitalVanishingStatement D C` (tempered
characters determine the regular orbital integrals of a discrete-series coefficient plus
compact tests on the norm-one group) follows from the regular orbital density statement for
discrete-series coefficients in split rank at most one,
`DiscreteSeriesCoefficientOrbitalDensityRankOneStatement`, applied to the linear real reductive
group `harrisSimilitude D C`. This module states the implication.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : Langlands.Shimura.CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : Langlands.Shimura.HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The regular orbital density statement for discrete-series coefficients in split rank at
most one, for the linear real reductive group `harrisSimilitude D C` with tempered
representations in universe `h`, implies the Harris statement
`HarrisNormOneCoefficientOrbitalVanishingStatement D C` at the same universe `h`. -/
def HarrisNormOneCoefficientOrbitalVanishingReductionStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  DiscreteSeriesCoefficientOrbitalDensityRankOneStatement.{w, w, h, h} (harrisSimilitude D C) →
    Langlands.Shimura.KottwitzReal.HarrisNormOneCoefficientOrbitalVanishingStatement.{u, v, w, h}
      D C

end Langlands.RealReductive.Bridge
