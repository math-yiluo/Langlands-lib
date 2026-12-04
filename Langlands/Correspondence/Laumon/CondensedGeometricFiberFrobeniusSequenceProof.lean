import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceReduction
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceOpenExtension
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceRegularProof

/-! # The Frobenius exact sequence on the geometric fibre -/

universe u

namespace Langlands.Henniart.Laumon

/-- The Frobenius exact sequence and geometric-fibre pushforward acyclicity for constructible
condensed `ℚ̄_ℓ`-module objects. -/
theorem condensedGeometricFiberFrobeniusSequence :
    CondensedGeometricFiberFrobeniusSequenceStatement.{u} :=
  condensedGeometricFiberFrobeniusSequence_of_inputs
    ⟨condensedFrobeniusSequenceLocallyFinitelyPresented, condensedFrobeniusSequenceOpenExtension⟩

end Langlands.Henniart.Laumon
