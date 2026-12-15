import Langlands.Shimura.PEL.HarrisNormOneCoefficientNonDiscreteVanishing
import Langlands.Shimura.PEL.HarrisNormOneCoefficientNonEllipticVanishingProof
import Langlands.Shimura.PEL.HarrisNormOneCoefficientEllipticConvergenceProof
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTemperedIntegrability
import Langlands.Shimura.PEL.HarrisNormOneRegularCharacterReduction
import Langlands.Shimura.PEL.HarrisNormOneCoefficientDensityReduction
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientOrbitalVanishingReduction
import Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof
import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientOrbitalDensityRankOneProof

/-! # The ordinary regular orbital formula for Harris discrete-series pseudo-coefficients

The rank-one orbital density theorem on the norm-one group lets us compare a compactly
supported test with a normalized inverse matrix coefficient via tempered characters. -/

open Algebra NumberField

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

theorem harrisRegularPseudoCoefficientOrdinaryOrbital :
    HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement.{u,v,w,h} D C :=
  harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs D C
    (harrisNormOneRegularCharacterReduction D C Langlands.Archimedean.harishChandraRegularCharacter)
    (harrisNormOneCoefficientTemperedIntegrability D C)
    (harrisNormOneCoefficientNonDiscreteVanishing D C)
    (harrisNormOneCoefficientNonEllipticVanishing D C)
    (harrisNormOneCoefficientEllipticConvergence D C)
    (harrisNormOneCoefficientDensity_of_orbitalVanishing D C
      (Langlands.RealReductive.Bridge.harrisNormOneCoefficientOrbitalVanishing_of_density D C
        (by
          let : Module.Finite ℚ A := D.finite_rat
          exact Langlands.RealReductive.discreteSeriesCoefficientOrbitalDensityRankOne _)))

end Langlands.Shimura.KottwitzReal
