import Langlands.Shimura.PEL.HarrisCMBettiTowerSemisimpleReduction
import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaProof
import Langlands.Shimura.PEL.HarrisCMAutomorphicCharacterSemisimpleProof

/-! # Semisimplicity of the complexified Betti tower of the Harris CM Shimura varieties

The complexified Betti tower of the Harris CM Shimura varieties is a semisimple representation
of the finite-adelic points of the unitary similitude group
(`CMHarrisComplexBettiTowerSemisimpleStatement`). The reduction
`cmHarrisComplexBettiTowerSemisimple_of_matsushima` derives this from Matsushima's formula for
the tower (`cmHarrisBettiTowerMatsushima`) and the semisimplicity of the automorphic forms of
each positive real central character (`cmHarrisAutomorphicCharacterSemisimple`). See
`HarrisCMBettiTowerSemisimpleProof.md`.
-/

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

/-- **Semisimplicity of the complexified Betti tower** (Harris–Taylor 2001, §III.2, printed
p. 103; Borel–Wallach, Theorem VII.5.2): if every nonzero element of `A` is a unit, then for
every embedding `K → ℂ`, every finite type `I` and every degree `i`, the smooth representation
of `GG(𝔸_f)` on the Betti tower `colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` is semisimple. -/
theorem cmHarrisComplexBettiTowerSemisimple
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] :
    CMHarrisComplexBettiTowerSemisimpleStatement D C ρ :=
  cmHarrisComplexBettiTowerSemisimple_of_matsushima D C ρ
    (cmHarrisBettiTowerMatsushima D C ρ)
    (cmHarrisAutomorphicCharacterSemisimple D C)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
