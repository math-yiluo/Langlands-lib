# Recovering an operator from its value at the identity

For a Weyl lift $w$, write $I_\nu$ for the source smooth induction and $V$
for the inducing Hilbert space. `CovariantEvaluation` requires that for
every $F\in I_\nu$ the function
$$
g\longmapsto L_\nu(\operatorname{Ind}_\nu(g^{-1})F)
$$
satisfy the target parabolic transformation law at $w\nu$. This holds for
`origin` of any intertwiner. Conversely, a continuous linear map
$L_\nu:I_\nu\to V$ with this property defines a continuous intertwiner by
the displayed formula. The proof bounds $L_\nu$ by finitely many compact
derivative seminorms and applies the smoothness and continuity theorems of
`CoverInducedSectionTranslatedEvaluation`. Intertwining follows from the
group law.

`covariant_of_regular` continues covariance of a regular family from a nonempty
open subset of a preconnected open set. Transport the input as a flat section,
test with the continuous dual of $V$, and use the scalar identity theorem on
the difference of the two sides. The parameter in the split character is
complex linear. The other operator on the right is fixed and can be absorbed
into the test. Specializing back to the starting parameter recovers the
original input. For `hilbertTest_of_regular`, extend the Hilbert test to
the ambient $L^2$ space by Hahn–Banach and compose with the continuous map
from continuous functions to $L^2$. Compact restriction is unchanged under
flat transport, so the compact test of regularity applies.

`nonempty_shiftFormula_of_origin` combines these facts on the convex shifted
region $U_j$ of `ArchimedeanWeylShift`. The measure is Borel, finite on
compact sets, and satisfies `MeasureLaw`. The quotient admits opposite
representatives and the inducing representation is unitary. A meromorphic
extension of the integral evaluation supplies a single entire denominator
and regular evaluation agreeing with the scaled integral on $U_0$. This
open subset is nonempty by chamber convergence. Propagation of covariance
and reconstruction give a numerator on $U_j$, set to zero outside that
region. Agreement at every group element on $U_0$ follows by translation.

Finally `continuationOfMoments` uses the finite reconstruction in
`ArchimedeanMomentEvaluation` for each positive shift, followed by
`continuationOfShifts`. Its hypothesis is meromorphic extendibility of
every determinant moment on the corresponding shifted region.
