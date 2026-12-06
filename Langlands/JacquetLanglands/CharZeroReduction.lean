import Langlands.JacquetLanglands.CorrespondenceInputs.SquareIntegrableTransfer
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransfer
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondenceProof
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.Existence
import Langlands.JacquetLanglands.Uniqueness

/-!
# The local Jacquet–Langlands correspondence in characteristic zero from its inputs
-/

noncomputable section

namespace Langlands.JacquetLanglands

universe u uV uW

/-- The local Jacquet–Langlands correspondence in characteristic zero follows from transfer
existence in both directions in the unitary case and from elliptic trace separation. -/
theorem jacquetLanglandsCharZero_of_inputs
    (hSquareIntegrable : SquareIntegrableTransferExistenceStatement.{u, uV, uW})
    (hUnitary : UnitaryDivisionTransferExistenceStatement.{u, uV, uW})
    (hsep : BaseChange.EllipticDiscreteTraceSeparationStatement.{u, 0, uV, uV}) :
    JacquetLanglandsCharZeroStatement.{u, uV, uW} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hdim
  have hFD : IrreducibleDivisionUnitsFiniteDimensional.{u, uW} F D :=
    irreducibleDivisionUnitsFiniteDimensional F D
  refine ⟨⟨fun A hA hA' =>
      exists_isJacquetLanglandsSmoothPair_of_squareIntegrable
        (hSquareIntegrable F D n hdim) A hA hA',
    fun B hB hB' =>
      exists_isJacquetLanglandsSmoothPair_of_unitary hdim (hUnitary F D n hdim) B hB hB',
    fun _ _ _ h₁ h₂ => h₁.nonempty_iso_right hFD h₂,
    fun _ _ _ h₁ h₂ => h₁.nonempty_iso_left (regularEllipticCorrespondence F D n hdim) hsep h₂⟩,
    jacquetLanglandsCentralCharacterCompatibility hFD, jacquetLanglandsTwistCompatibility⟩

end Langlands.JacquetLanglands
