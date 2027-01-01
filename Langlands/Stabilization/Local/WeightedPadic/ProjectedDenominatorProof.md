# Clearing standard operators along projected character tori

`projectedDenominator` proves `ProjectedDenominatorStatement`. The proof uses the
standard integral on a common fixed block and the root factorization of its
Laurent denominator. The compactness assumption concerns the *projected*
height on the radical quotient, at each compact chart point.

## Changing a presentation

`StandardChart.continues_cross` transfers continuation across an identity of
cross products when the new denominator is nonzero as a polynomial. One must
check the integral also at zeros of the old denominator. As in the construction
of the standard fraction, take a presentation of the integral on an open
region containing a whole translate of the unitary torus. Its denominator is
nonvanishing on the region. On a nonempty open subset the old denominator is
also nonzero, so uniqueness of the integral and cancellation give equality of
the new cross products with this presentation. Finite Laurent expansions
extend the identity to every twist. Cancel the presentation denominator on the
translate and use `clears_of_translates` to obtain the cleared identity at each
convergent integral. The nonzero new denominator and the nonempty interior of
convergence then give continuation.

## Separating the root factors

Apply `rootDenominator` with `standardComposition`. By `Wall.generator` the
support of each root factor lies in a cyclic subgroup of the height lattice.
If the projection kills the generator, put the factor into a product $k$.
Otherwise the projection is injective on this subgroup since the target is a
subgroup of a real vector space. Put these factors into a product $d$.
On each translate their evaluations have distinct projected frequencies
within each factor. Indeed, grouping by projected frequency and applying
`phase_coeff` on a neighborhood would force every coefficient to vanish if
the factor vanished on an open set. Thus each such factor, and hence $d$,
is nonzero on a dense open subset of every translate. Both products are
nonzero Laurent polynomials, since nonvanishing loci on the complex torus are
open and dense. The empty product is the monomial at zero with coefficient one.

## Removing the kernel product

Transfer continuation to the presentation $p/(kd)$ provided by the root
identity. For each test $l$ given by an input vector, evaluation at a compact
chart point and an algebraic linear functional on the inducing space,
`intertwiningCoefficient` identifies $l(p)$ coefficientwise with
$k*(d*g)$. Here $*$ denotes convolution and $g$ is the function of integrals
over individual height fibers. Local constancy of the height gives only
finitely many height values on each compact projected fiber. This gives finite
support on each projected fiber for $g$ and for $d*g$.

Convolution by $k$ preserves projected degrees. If $d*g$ is nonzero on one
degree, its restriction there, extended by zero, is a nonzero Laurent
polynomial. Its product with $k$ is nonzero, so that degree meets the support
of $p$. Only finitely many degrees can occur. Thus $d*g$ has finite support
and $l(p)$ is divisible by $k$.

The linear forms with this divisibility property form a subspace of the dual
of the operator space. The tests separate operators by injectivity of the
output inclusion, restriction of sections to the compact subgroup, and
separation by the algebraic dual. The annihilator of that subspace is
therefore zero. Finite dimensionality gives the entire dual. Reassembling the
divided coordinates in a basis gives a Laurent numerator $p'$ with $p=kp'$.
A second application of `continues_cross` yields the presentation $p'/d$.
