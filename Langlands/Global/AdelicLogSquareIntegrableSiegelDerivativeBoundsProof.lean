import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction
import Langlands.Global.AdelicLocalL2DerivativeBoundProof
import Langlands.Global.AdelicSiegelRationalConjugateCountingProof

/-! # Siegel bounds for derivatives of weighted square-integrable adelic forms

`logSquareIntegrableSiegelDerivativeBounds` proves
`LogSquareIntegrableSiegelDerivativeBoundsStatement` (the implication (ii) ⇒ (i) of Delorme 2023,
Proposition 3.5) by applying `logSquareIntegrableSiegelDerivativeBounds_of_reduction` to the local
`L²` bound `adelicLocalL2DerivativeBound` and the rational point count
`siegelRationalConjugateCounting`. -/

namespace Langlands.Global

/-- **Siegel bounds for derivatives of weighted square-integrable adelic forms** (Delorme 2023,
Proposition 3.5, (ii) ⇒ (i)). -/
theorem logSquareIntegrableSiegelDerivativeBounds :
    LogSquareIntegrableSiegelDerivativeBoundsStatement :=
  logSquareIntegrableSiegelDerivativeBounds_of_reduction adelicLocalL2DerivativeBound
    siegelRationalConjugateCounting

end Langlands.Global
