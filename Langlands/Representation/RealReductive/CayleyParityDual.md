# Sign characters supported on roots of the required parity

For a relative coroot family $F$ and a coefficient $\rho$, `HasParityAt`
is the individual test in `HasRelativeParity`. The coroot sign in the zero
Levi must have an eigenvector in $\rho$ with the specified relative parity
sign. The binary space `parityDual` consists of the elements of `signDual`
whose coefficients at the failed tests are zero. Equivalently these are
linear forms vanishing on the compact signs and on all coordinate vectors
at failed tests.

`hasCayleyDecomposition_of_parityDual` uses the cardinality of this space
as a proposed upper bound for the complex dimension of the induction
commutant. Under this bound it proves the transformed decomposition for
imaginary induction of an irreducible discrete series on full real points,
given the series vector in the family and vanishing of the exponent on
its coroots.

The proof reduces to `hasCayleyDecomposition_of_signDual` by induction on
the size of the family. If all tests pass, including for the empty family,
the two character spaces coincide. Otherwise delete a failed coordinate
$i$. Compose a linear form with insertion of zero at $i$. On a projected
sign vector this gives its original value because the discarded multiple
of the $i$th coordinate vector contributes zero. In particular this map is
injective and the restricted form vanishes on the compact signs of the
shorter family. The remaining parity tests agree by
`relativeParitySign_eraseRoot`, so the restriction lies in the shorter
family's `parityDual`. This injection preserves the required inequality.

Finally `SeriesCartan.hasCayleyDecomposition_of_vanishingFamily` applies
this argument to `CayleyVanishingFamily`. The hypotheses on the split test
vectors include the imaginary trace dual and require even real pairings
on the vanishing subsystem. The commutant bound remains a hypothesis.
