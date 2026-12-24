import Langlands.Shimura.PEL.HarrisCMAutomorphicKottwitzEulerCharacteristicIndexReductionProof
import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeProof
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTestsProof
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationFromCovolumes
import Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceProof
import Langlands.Global.UnitarySimilitudeInnerTwistCovolume

/-! # Euler–Poincaré integrality for Harris automorphic forms -/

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

open Langlands.Global

/-- The alternating sum of the Hecke multiplicities at each level is divisible by `n`. -/
theorem cmHarrisAutomorphicKottwitzEulerCharacteristic [Module.Finite K W] :
    CMHarrisAutomorphicKottwitzEulerCharacteristicStatement D C ρ :=
  cmHarrisAutomorphicKottwitzEulerCharacteristicIndexReduction D C ρ
    (cmHarrisAutomorphicMatsushimaHecke D C ρ)
    (fun [Algebra K ℂ] =>
      harrisKottwitzPseudoStabilization_fromCovolumes.{0,0,0,0,0} D C ρ
        unitarySimilitudeInnerTwistCovolume similitudeCongruenceVolumeOrderIndependence)
    (fun [Algebra K ℂ] => harrisKottwitzIndexRealTests.{0,0,0,0,0} D C ρ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
