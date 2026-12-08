import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeReduction
import Langlands.Shimura.PEL.HarrisAutomorphicCharacterSpectralDecomposition
import Langlands.Shimura.PEL.HarrisAutomorphicCharacterFiniteLengthReduction
import Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissibleProof
import Langlands.Shimura.PEL.HarrisGKFinitenessProof
import Langlands.Shimura.PEL.HarrisRealFinitePartIrreducibility

/-! # Proof of Matsushima's formula for the Hecke multiplicities of Harris automorphic forms

* `cmHarrisAutomorphicMatsushimaHecke` proves `CMHarrisAutomorphicMatsushimaHeckeStatement`.

See `HarrisCMAutomorphicMatsushimaHeckeProof.md`.
-/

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

/-- **Matsushima's formula for the Hecke multiplicities of Harris automorphic forms.** -/
theorem cmHarrisAutomorphicMatsushimaHecke [Module.Finite K W] :
    CMHarrisAutomorphicMatsushimaHeckeStatement D C ρ :=
  cmHarrisAutomorphicMatsushimaHecke_of_inputs D C ρ
    (harrisAutomorphicCharacterSpectralDecomposition D C)
    (harrisAutomorphicCharacterFiniteLength_of_levelAdmissible D C
      (harrisAutomorphicLevelAdmissible D C) (harrisGKFiniteness.{0, 0, 0, 0} D C))
    (harrisRealFinitePartIrreducibility.{0, 0, 0, 0} D C)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
