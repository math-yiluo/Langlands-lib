import Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaReduction
import Langlands.Shimura.PEL.HarrisCMBettiSmoothLevelProof
import Langlands.Shimura.PEL.HarrisCMAutomorphicSmoothLevelProof

/-! # Matsushima's formula at each small Harris CM level

See `HarrisCMBettiLevelMatsushimaProof.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- Matsushima's formula at each small CM level: for division data, every embedding `K → ℂ`
and every degree, the complexified Betti cohomology presheaf on small levels is isomorphic to
the direct sum over the characters of the positive real scalars of the relative Lie algebra
cohomology of the automorphic forms of that central character. -/
theorem cmHarrisBettiLevelMatsushima
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] :
    CMHarrisBettiLevelMatsushimaStatement D C ρ :=
  cmHarrisBettiLevelMatsushima_of_comparisons D C ρ
    (cmHarrisBettiSmoothLevel D C ρ) (cmHarrisAutomorphicSmoothLevel D C ρ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
