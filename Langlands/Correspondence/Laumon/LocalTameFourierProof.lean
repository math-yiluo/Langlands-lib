import Langlands.Correspondence.Laumon.LocalTameFourierAssembly
import Langlands.Correspondence.Laumon.LocalFourierExactReduction
import Langlands.Correspondence.Laumon.LocalFourierConcentrationProof
import Langlands.Correspondence.Laumon.TameLocalFourierConstantExtensionProof
import Langlands.Correspondence.Laumon.LocalFourierTameCharacterProof
import Langlands.Correspondence.Laumon.TraitSpecializationTriangleProof
import Langlands.Correspondence.Laumon.LocalFourierBaseLineTensorProof

/-!
# The local Fourier transforms of tame inputs

Proof of `LocalFourierTameVanishingStatement`, the tame case of Laumon (1987),
Théorème (2.4.3)(i) b), (ii) b) and (iii) b), proved in (2.5.1)–(2.5.3.1): for every local
Fourier system and every arithmetic lisse input with trivial wild inertia action, the local
transform `F^(0,∞')` of an input at `0` and the transform `F^(∞,0')` of an input at `∞` are
finite modules of the input's rank on which wild inertia acts trivially, and `F^(∞,∞')` of an
input at `∞` vanishes.

The theorem `localFourierTameVanishingAssembly` derives the statement from six statements; this
module applies it to the Library theorems proving them.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Laumon (1987), (2.5.3).** For every arithmetic lisse input with trivial wild inertia
action, the first two local Fourier transforms are finite of the input's rank with trivial wild
inertia action, and the transform `F^(∞,∞')` vanishes. -/
theorem localFourierTameVanishing : LocalFourierTameVanishingStatement.{u} :=
  localFourierTameVanishingAssembly (localFourierExactReduction localFourierConcentration)
    localFourierConcentration tameLocalFourierConstantExtension localFourierTameCharacter
    traitSpecializationTriangleExists localFourierBaseLineTensor

end Langlands.Henniart.Laumon
