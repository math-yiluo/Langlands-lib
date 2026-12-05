import Langlands.Correspondence.Laumon.LocalTameFourierExactness
import Langlands.Correspondence.Laumon.LocalTameFourierBaseLineTensor
import Langlands.Correspondence.Laumon.TameLineSubobject

/-!
# The tame local Fourier theorem from its geometric inputs

Laumon (1987), (2.5.1)–(2.5.3.1), printed pp. 165–167. The rank, tameness and
infinity-to-infinity vanishing theorem `LocalFourierTameVanishingStatement` follows from six
geometric statements about the local Fourier transforms and the henselian end trait: exactness
and concentration of the local transforms, their compatibility with finite constant extension,
the two character formulas of (2.5.3.1), the specialization triangle of the end trait and the
compatibility of the local transforms with tensoring by a line from the base. The arithmetic
inputs of the dévissage (the line subobject after constant extension and the classification of
tame lines) are proved and are not hypotheses here.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- `LocalFourierTameVanishingStatement` follows from exactness and concentration of the local
Fourier transforms, finite constant extension of tame local Fourier stalks, the tame character
formulas, the specialization triangle of the end trait and base-line tensor compatibility. -/
def LocalFourierTameVanishingAssemblyStatement : Prop :=
  LocalFourierExactStatement.{u} → LocalFourierConcentrationStatement.{u} →
    TameLocalFourierConstantExtensionStatement.{u} → LocalFourierTameCharacterStatement.{u} →
    TraitSpecializationTriangleStatement.{u} → LocalFourierBaseLineTensorStatement.{u} →
    LocalFourierTameVanishingStatement.{u}

/-- The six geometric inputs give the tame local Fourier theorem. -/
theorem localFourierTameVanishingAssembly :
    LocalFourierTameVanishingAssemblyStatement.{u} :=
  fun hExact hConc hConst hChar hTrait hTensor =>
    tameLocalFourierReduction hExact hConc tameLisseLineAfterConstantExtension hConst
      (tameLocalFourierLineReduction tameLisseLineDecomposition hChar
        (localTameFourierReferenceStalks hTrait) (localTameFourierBaseLineTensor hTensor))

end Langlands.Henniart.Laumon
