# A polynomial relation for each continued Eisenstein centre operator

Module `Langlands.Global.AdelicEisensteinCenterPolynomial`.
`eisensteinCenterPolynomial` proves `EisensteinCenterPolynomialStatement`. Its inputs
are the finite Levi transfer and Fréchet meromorphic continuation. For a smooth
automorphic inducing datum and a supplied pointwise continuation, one finite centre map
\(p\) and one cofinite Levi ideal \(J\) work for all spectral parameters. For each fixed
ambient central element \(z\), a finite combination of powers of \(z\) with entire
coefficients annihilates the continued series throughout its pointwise holomorphy
domain. The constant coefficient at a parameter is nonzero when the shifted image of
\(p(z)\) in the Levi quotient equals \(1\).

The proof takes the common transfer and ideal from `parameterTwistCenterFamily`.
In the quotient \(D=Z_M/J\), apply `envelopingCenterShiftCharpoly` to \(p(z)\).
The resulting polynomial specializes at the differential \(d\chi_\lambda\) of the
actual Levi parameter character. Since \(d\chi_\lambda\) is complex linear in
\(\lambda\), each coefficient is a polynomial in finitely many complex linear
functions in the chosen parameter chart. The proof uses the unspecialized degree plus
one as a common bound for the number of terms.

Evaluate the specialized polynomial at \(z\). Its image in \(D\) vanishes by
Cayley–Hamilton, so the ambient operator annihilates every infinite slice of the
parameter twist. `exists_regular_eisensteinSeries_slices` transfers annihilation to
the defining Eisenstein sum throughout an open regular region. Expanding the
polynomial yields the finite entire-weighted identity, and
`eisensteinDifferentialContinuation` carries it to the supplied holomorphy domain
in the actual smooth rational function space.

The relation supplies the spectral infinitesimal-character step in Delorme,
*On the spectral theorem of Langlands* (2023), §4, (4.6).
