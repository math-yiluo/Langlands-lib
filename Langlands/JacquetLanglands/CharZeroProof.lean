import Langlands.BaseChange.EllipticDiscreteTraceSeparationProof
import Langlands.JacquetLanglands.CharZeroReduction
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransferProof
import Langlands.JacquetLanglands.SquareIntegrableTransferProof

/-!
# The local Jacquet–Langlands correspondence in characteristic zero

Deligne–Kazhdan–Vignéras (1984), Théorème principal for `m = 1` with item d: over a
nonarchimedean local field of characteristic zero, the Jacquet–Langlands relation between
irreducible essentially square-integrable representations of `GL_n(F)` and irreducible
admissible representations of `Dˣ` is a bijection on isomorphism classes, compatible with
central characters and twists. See the paired Markdown.
-/

namespace Langlands.JacquetLanglands

/-- The local Jacquet–Langlands correspondence in characteristic zero. -/
theorem jacquetLanglandsCharZero.{u, uV, uW} :
    JacquetLanglandsCharZeroStatement.{u, uV, uW} :=
  jacquetLanglandsCharZero_of_inputs
    squareIntegrableTransferExistence.{u, uV, uW}
    unitaryDivisionTransferExistence.{u, uV, uW}
    BaseChange.ellipticDiscreteTraceSeparation.{u, 0, uV, uV}

end Langlands.JacquetLanglands
