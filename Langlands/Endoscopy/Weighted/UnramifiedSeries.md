# Unramified power series and twisted rationality

Let $F$ be a local field with separable closure $\Omega$ and let $\pi$ be
a finite unramified quotient of its absolute Galois group. For finite fields
$K/k$, `UnramifiedSeries` describes an embedding of $K[[t]]$ into $\Omega$
as a $k$-algebra. Its image consists of integral elements and contains every
integral element fixed by the kernel of $\pi$. The image of $t$ has additive
valuation one. A specified Galois element acts on this disc by arithmetic
Frobenius on the coefficients. Each absolute Galois element agrees with a
nonnegative power of that element both on the disc and in the quotient.
The results here take these coordinate data as input.

For $y_i\in K[[t]]$ interpreted as values of linearized homogeneous
generators, `rational_iff_fr` tests twisted rationality at just the specified
Frobenius. The forward implication uses the matrix formula of
`InvariantMatrix`. Conversely the formula for the generators gives equality
of algebra maps by `point_ext`. Iterating this equality gives the action on
every invariant for every nonnegative power. The entire evaluation factors
through the disc, so the simultaneous power condition gives the equality for
an arbitrary Galois element.

By injectivity and coefficientwise Frobenius, `rational_iff_coeff` then tests
the matrix equation separately on each coefficient of the series. The same
matrix occurs in every order because its entries belong to $k$.
`exists_series` applies this to an integral rational invariant point. Its
values are fixed by the kernel of the quotient, so each generator value has
an expansion in the disc. The resulting point agrees with the original one
on the generators and hence on all invariants.

Finally, `valuation_of_coeff_eq` records the jet estimate used for local
approximation. If the first $m$ coefficients agree, the difference is a
multiple of $t^m$. The valuation bound follows from integrality of the
remaining factor and the normalization of the parameter.
