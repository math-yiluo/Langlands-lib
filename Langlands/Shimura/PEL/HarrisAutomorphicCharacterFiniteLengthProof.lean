import Langlands.Shimura.PEL.HarrisAutomorphicCharacterFiniteLengthReduction
import Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissibleProof
import Langlands.Shimura.PEL.HarrisGKFinitenessProof

/-! # Finite length of Harris automorphic forms at fixed level and infinitesimal character

The theorem `harrisAutomorphicCharacterFiniteLength` proves
`HarrisAutomorphicCharacterFiniteLengthStatement D C`: for a division algebra `A`, an independent
family of nonzero `(𝔤_ℂ, K_∞)`-submodules of `𝒜_χ₀` consisting of `J`-fixed forms with
infinitesimal character `c` is indexed by a finite type.

It applies the reduction `harrisAutomorphicCharacterFiniteLength_of_levelAdmissible` to its two
inputs: admissibility of the `J`-fixed forms of `𝒜_χ₀` with infinitesimal character `c`
(`harrisAutomorphicLevelAdmissible`, Harish-Chandra's finiteness theorem for automorphic forms),
and Harish-Chandra's finiteness of irreducible admissible `(𝔤_ℂ, K_∞)`-modules with a given
infinitesimal character (`KottwitzReal.harrisGKFiniteness`).

See `HarrisAutomorphicCharacterFiniteLengthProof.md`.
-/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Finite length at a fixed level and infinitesimal character.** For a division algebra `A`,
an independent family of nonzero `(𝔤_ℂ, K_∞)`-submodules of `𝒜_χ₀` consisting of `J`-fixed forms
on which the centre of `U(𝔤_ℂ)` acts through `c` is indexed by a finite type. -/
theorem harrisAutomorphicCharacterFiniteLength :
    HarrisAutomorphicCharacterFiniteLengthStatement D C :=
  harrisAutomorphicCharacterFiniteLength_of_levelAdmissible D C
    (harrisAutomorphicLevelAdmissible D C) (KottwitzReal.harrisGKFiniteness D C)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
