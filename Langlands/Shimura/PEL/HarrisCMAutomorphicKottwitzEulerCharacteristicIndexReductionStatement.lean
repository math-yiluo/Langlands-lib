import Langlands.Shimura.PEL.HarrisCMAutomorphicKottwitzEulerCharacteristicStatement
import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeStatement
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationStatement
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests

/-! # Euler–Poincaré integrality from the Harris index tests -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- Matsushima's Hecke multiplicity formula, pseudo-stabilization and the two index tests
imply the divisibility of the alternating sum of Hecke multiplicities by `n`. -/
def CMHarrisAutomorphicKottwitzEulerCharacteristicIndexReductionStatement [Module.Finite K W] :
    Prop :=
  CMHarrisAutomorphicMatsushimaHeckeStatement D C ρ →
  (∀ [Algebra K ℂ], HarrisKottwitzPseudoStabilizationStatement.{0,0,0,0,0} D C ρ) →
  (∀ [Algebra K ℂ], HarrisKottwitzIndexRealTestsStatement.{0,0,0,0,0} D C ρ) →
  CMHarrisAutomorphicKottwitzEulerCharacteristicStatement D C ρ

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
