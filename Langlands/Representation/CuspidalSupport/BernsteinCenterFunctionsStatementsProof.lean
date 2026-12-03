import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsProof
import Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsProof
import Langlands.Representation.CuspidalSupport.BernsteinCentralIdempotentFunctionProof

/-! # Combined proof of Renard VI.10.4, Theorem and Remarks 1–2

The combined statement is the conjunction of the description of the centre of one Bernstein
block, the description of the whole centre by functions on `Ω(G)`, and the characterization of
the central idempotent of a block. Each conjunct has its own published proof.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- The three component theorems prove the combined statement of Renard VI.10.4,
Theorem and Remarks 1–2. -/
theorem bernsteinCenterFunctionsStatements : BernsteinCenterFunctionsStatements.{uF, uV} :=
  ⟨bernsteinBlockCenterFunctions.{uF, uV}, bernsteinCenterFunctions.{uF, uV},
    bernsteinCentralIdempotentFunction.{uF, uV}⟩

end Langlands.CuspidalSupport
