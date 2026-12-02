import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentityReductionStatement
import Langlands.TraceFormula.TwoPlaceAssembly
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof

/-!
# The two-place character identity from the global comparison

This module proves `DivisionTwoPlaceIdentityReductionStatement`: the two-place character
identity of Deligne–Kazhdan–Vignéras (§B.1) follows from the cuspidal trace comparison of a
division algebra with `GL_n`, the spectral expansion of `L²([GL_n])`, the exact restricted
tensor product trace factorization, the finiteness of relative Hecke classes and the local
genericity of cuspidal summands. See the paired Markdown.
-/

namespace Langlands.JacquetLanglands

universe u uV uW

/-- **The two-place character identity from the global comparison** (Deligne–Kazhdan–Vignéras,
§B.1.a–e and the opening of §B.1.f). The archimedean trace class statement needed by the assembly
`TraceFormula.divisionTwoPlaceIdentity_of_inputs` is `TraceFormula.archimedeanUnitaryTraceClass`. -/
theorem divisionTwoPlaceIdentityReduction :
    DivisionTwoPlaceIdentityReductionStatement.{u, uV, uW} :=
  fun hGT hsplit hfact hfin hgen =>
    TraceFormula.divisionTwoPlaceIdentity_of_inputs hGT hsplit hfact hfin hgen
      TraceFormula.archimedeanUnitaryTraceClass.{0, 0}

end Langlands.JacquetLanglands
