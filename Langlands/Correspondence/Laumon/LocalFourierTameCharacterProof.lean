import Langlands.Correspondence.Laumon.LocalTameFourierFiniteCyclesReduction
import Langlands.Correspondence.Laumon.FourierFiniteCyclesProof

/-!
# The local Fourier transforms of the trivial and Kummer characters

Proof of `LocalFourierTameCharacterStatement` (Laumon 1987, Proposition (2.5.3.1), p. 165):
the reduction `localFourierTameFiniteCyclesReduction`, which derives the statement from the
finite vanishing-cycles package `FourierFiniteVanishingCyclesStatement`, applied to the proof
`fourierFiniteVanishingCycles` of that package (Proposition (2.3.2.1) and the exact sequence of
(2.3.2), pp. 159–160).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Laumon (2.5.3.1)**: for `ψ ≠ 1` and every compatible local Fourier system, the local
Fourier transforms `F^(0,∞')` and `F^(∞,0')` of the trivial line `E` are equivariantly
isomorphic to `E` and `E(−1)`, those of a nontrivial Kummer line `K_χ(t)` to
`K_χ(t') ⊗ G(χ, ψ)` and `K_χ(t') ⊗ G(χ⁻¹, ψ)`, and `F^(∞,∞')` of both lines is zero. -/
theorem localFourierTameCharacter : LocalFourierTameCharacterStatement.{u} :=
  localFourierTameFiniteCyclesReduction fourierFiniteVanishingCycles

end Langlands.Henniart.Laumon
