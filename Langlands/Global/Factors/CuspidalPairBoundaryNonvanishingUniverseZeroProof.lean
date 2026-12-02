import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingTCProof
import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroStatement
import Langlands.Global.Factors.CuspidalPairPoleProof

/-!
# Nonvanishing of partial cuspidal pair L-functions on `Re s = 1`

Proof of `CuspidalPairBoundaryNonvanishingStatement` in every universe, and of its
instance `CuspidalPairBoundaryNonvanishingUniverseZeroStatement` at number fields in
`Type`, from the completed pole theorem and the Landau positivity argument. See the
paired Markdown for the route and its sources.
-/

set_option autoImplicit false

universe u uQ

namespace Langlands.Global

open CuspidalPairPartialContinuation (exists_partialPairL)

/-- **Shahidi (1981), Theorem 5.2**, for actual cuspidal realizations over every number
field: the partial pair L-function exists as a meromorphic function and has no zero on
the line `Re s = 1`. The completed pole theorem gives the partial continuation at each
number field, and the fieldwise Landau argument gives the boundary orders. -/
theorem cuspidalPairBoundaryNonvanishing :
    CuspidalPairBoundaryNonvanishingStatement.{u, uQ} := by
  intro F _ _ _
  exact cuspidalPairBoundaryNonvanishingAt_of_continuation
    (exists_partialPairL
      (cuspidalPairPoleAt_of_statement CuspidalPairPoles.cuspidalPairPole.{u, u} F)
      cuspidalPairAbsoluteConvergence.{u, u})

/-- The boundary nonvanishing theorem at number fields in `Type`. -/
theorem cuspidalPairBoundaryNonvanishingUniverseZero :
    CuspidalPairBoundaryNonvanishingUniverseZeroStatement.{uQ} :=
  cuspidalPairBoundaryNonvanishing.{0, uQ}

end Langlands.Global
