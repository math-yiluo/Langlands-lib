import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaReduction
import Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaProof

/-! # Matsushima's formula for the complexified Betti tower of the Harris CM Shimura varieties

Matsushima's formula holds for the complexified Betti tower of the Harris CM Shimura varieties
(`CMHarrisBettiTowerMatsushimaStatement`): it follows from Matsushima's formula at each small
level (`cmHarrisBettiLevelMatsushima`) by the passage to the tower
`cmHarrisBettiTowerMatsushimaStatement_of_level`. See `HarrisCMBettiTowerMatsushimaProof.md`.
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

/-- **Matsushima's formula for the Harris CM tower** (Borel–Wallach, Theorem VII.5.2;
Harris–Taylor 2001, §III.2, printed p. 103): if `A` is a division algebra, then for every
embedding `K → ℂ`, every finite type `I` and every degree `i`, the complexified Betti tower
`colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` is isomorphic, as a representation of `GG(𝔸_f)`, to
`⨁_{(j, χ) ∈ I × X} H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`, where `X` is the group of characters of the
positive real scalars, `𝒜_χ` the space of automorphic forms of central character `χ` and
`W_{χ⁻¹}` the coefficient vectors of central character `χ⁻¹`. -/
theorem cmHarrisBettiTowerMatsushima
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] :
    CMHarrisBettiTowerMatsushimaStatement D C ρ :=
  cmHarrisBettiTowerMatsushimaStatement_of_level D C ρ (cmHarrisBettiLevelMatsushima D C ρ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
