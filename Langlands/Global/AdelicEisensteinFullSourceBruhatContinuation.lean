import Langlands.Global.AdelicFullSourceBruhatContinuationReduction
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationProof

/-! # Continuation of the full-source Bruhat summands -/

set_option autoImplicit false

namespace Langlands.Global

/-- The full-source summands in Lapid's Bruhat expansion (Proposition 4 and (12)) have
pointwise meromorphic continuations with a common domain of holomorphy containing the
imaginary axis. They agree with the summands on a convergence chamber, and their
imaginary specializations are automorphic. Apply the full-source Bruhat reduction to
the finite intertwining expansion and the imaginary-axis continuation of relative
Eisenstein series. -/
theorem eisensteinFullSourceBruhatContinuation : EisensteinFullSourceBruhatContinuationStatement :=
  fullSourceBruhatContinuationReduction intertwiningSquareIntegrableExpansion
    relativeEisensteinImaginaryContinuation

end Langlands.Global
