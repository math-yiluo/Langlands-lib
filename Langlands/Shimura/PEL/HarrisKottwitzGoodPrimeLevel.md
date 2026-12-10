# The Harris level at almost all primes

The good-prime conditions for a fixed compact open level in Kottwitz's
*On the λ-adic representations associated to some simple Shimura varieties*
(Invent. Math. 108, 1992, pp. 655–656) identify its local factor with the
level of a standard unramified chart. The prime-local PEL datum of §5 also
requires that factor to be the stabilizer of its lattice.

`mem_chartLevel_iff_stabilizes_harrisOrderPadicLattice` first identifies the
matrix coordinates of a local point with the coordinates of the
corresponding \(p\)-adic unit. For an integral chart, membership in the
chart level means that the unit and its inverse lie in the completed
Harris order. These elements then both preserve the order by right
multiplication. Conversely, if multiplication by the unit maps the
order onto itself, the image of \(1\) is the unit and a preimage of \(1\)
is its inverse.

`exists_harrisOrderPrimeLocalDatum_at_splitLevels` excludes the primes
where an integral chart fails to give the local factor, the primes
where the trace-dual lattice may differ, and the primes below the
denominators of the determinant coefficients. It constructs the datum
using an integral chart whose level is the local factor. Every chart
occurring in a product decomposition of the same compact open level has
that same factor, since the factor equals the local projection of the
compact open level. The order of the datum is the localized span of the
global Harris order.
