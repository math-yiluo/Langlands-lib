# Compact support from finite orbit polynomials

`OrbitPolynomial.SupportStatement` gives a criterion for the compact
parameter bounds used in localization of one-datum transfer. It also gives
finiteness over each source parameter. Both conclusions concern the
correspondence `NormData.Related`, including points outside the regular
locus.

## Coordinate hypotheses

Write $P,Q$ for the source and target parameter spaces. The set `fiber`
over $s\in P$ consists of the parameters of rational target points related
to some rational source point of parameter $s$. The two points are
compared over the algebraic closure as in `SimultaneousTransfer.GeometricNorm`.

`Coordinates` requires a finite family of $F$-valued coordinates embedding
$Q$ as a closed subset of a product of copies of $F$. On the geometric
target torus these coordinates are represented by elements $a_i$ of a
commutative ring $A$ with evaluation homomorphisms at torus points.
There is a finite group acting by ring automorphisms. The intended example
is the source Weyl action on functions on the quotient torus. The criterion
only uses a finite action.

For each coordinate form the monic polynomial

$$
P_i(X)=\prod_{a\in\operatorname{Orb}(a_i)}(X-a).
$$

`prodXSubSMul` takes each distinct element of the orbit once. The
coefficients are invariant. The `source` hypothesis requires the polynomial
obtained by evaluation at $\xi(t)$ to be defined over $F$ for every
rational source point geometrically represented by $te$. It must depend
only on the source parameter, with each coefficient extending continuously
to $P$. The `target` hypothesis identifies the value of $a_i$ on the
target torus with the target coordinate whenever the torus representative
times $e'$ is geometrically conjugate to a rational target point.

These hypotheses are separate on the two groups. For related points one
may use the same $t$ and $\xi(t)$, so the target coordinate is a root of
the specialized source polynomial. The degree is fixed on nonempty
fibres, and a bound for roots over a proper normed field gives uniform
bounds over compact subsets of $P$. The criterion assumes the existence
of the coordinates and the indicated descent of coefficients.

## Consequences for matching

At a nonarchimedean place use an invariant source parameter and a stable
target parameter, with zero-dimensional target space. Assuming
`Transfer.MatchingStatement`, a fixed source test has a match if and only
if its normalized matching rows can be realized by one stable test near
each target parameter. The local test may depend on the parameter.
Compact control and clopen cutoffs allow these tests to be combined. No map
of the whole target parameter space into the source parameter space is
required.

At an archimedean place the result supplies `Localization.CompactOver`
for the smooth localization criterion in `ArchimedeanLocalization`. Only
rows with rational norms occur in this compactness condition. Local
realization of the orbital sums remains a separate hypothesis.
