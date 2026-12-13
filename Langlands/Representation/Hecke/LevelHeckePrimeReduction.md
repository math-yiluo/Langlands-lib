# Prime reduction for level Hecke traces

For a compact open level $K$, `MatrixSeparation K d` says that matrix
representations over the complex numbers of sizes at most $d$ separate
elements of the complex level algebra. Assume this and second countability
of the group. Suppose a finite double-coset sum has zero trace in all
matrix representations of sizes at most $d^2$. Fix an integer linear
combination of its coefficients with nonzero value.

`MatrixSeparation.exists_prime_reduction` gives arbitrarily large primes $p$
and new coefficients over a field of characteristic $p$ on the same list of
double cosets. The chosen integer combination remains nonzero, and some
$p^n$-th power of the resulting element vanishes in the additive cocentre.
The exponent may depend on the prime and the coefficients.

The proof uses the integral form in `LevelHeckeIntegralForm`. Matrix
separation implies a Capelli identity of length $d^2+1$ by `IntegralCapelli`,
which transfers it through this integral form to each field. The single-coset
space is discrete and second countable, so its orbit space indexing the
basis is countable. This gives the rank hypothesis of
`HasCapelliIdentity.exists_pow_mk_eq_zero`.

Choose primes $p_i>i$ and use `ComplexUltraproduct` to lift the coefficients
to sequences over algebraically closed fields of cardinality continuum of
these characteristics. Along the ultrafilter the chosen combination stays
nonzero by the kernel description. The traces vanish along the ultrafilter
by `eventually_matrix_trace_eq_zero`, using the integral basis again.
Choose an index where both properties hold and the prime exceeds both $d^2$
and the prescribed bound. At this index the Capelli trace criterion gives
the desired power.
