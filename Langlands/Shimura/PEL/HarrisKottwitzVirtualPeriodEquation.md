# The period equation for the rational norms

`PeriodEquation` records simultaneous determinant data for rational scalars $a,a_0$, a Witt fraction $z$, an integer $s$ and two propositions expressing splitting and real parity. There are an exponent $m$ divisible by four, a unit $d$ of the Witt fraction field, a nonzero evaluation determinant $e$, an operator determinant $o$ and a rational determinant $g$ satisfying
$$
 a e^2 o = d^m g z a_0
$$
after mapping rationals into the Witt fraction field. The pair $g,o$ satisfies `IndexedGram`. The real test is equivalent to splitting or evenness of $v(e)+s$.

`WittQuadratic.periodEquation` supplies these data from compatible Frobenius and pairing identities for a frame on a CM field $M$, the averaged period row and the integral period index. Here $a,a_0$ are full field norms of the two multipliers and $z$ is the full tensor norm of the returned pairing factor. The proof identifies the rational algebra structures by uniqueness. It chooses a basis over the imaginary quadratic field and uses `frame_parity` to obtain an integral Dieudonné basis. The joint rational basis has size $[M:\mathbf Q]=2[E:\mathbf Q][M:K]$, divisible by four under the evenness hypothesis. The proof applies `indexedGram` and `returnedGram_det` on exactly these bases.

`PeriodEquation.evenAt` specializes to rational norms of changes of form at an unramified prime. Given nonzero $z$ with $v(z)=2s$ and the identification of the real test, `VirtualChange.evenAt_of_periodDet` gives the equivalence between the first local norm test and agreement of the second local norm test with the real one.
