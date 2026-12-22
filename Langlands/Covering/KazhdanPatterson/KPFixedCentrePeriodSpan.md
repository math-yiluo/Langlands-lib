# Periodic tests span the elliptic power tests

The submodule `kpEllipticPeriodSpan` is the complex span of the translated
subgroup indicators satisfying `IsKPEllipticPeriodTest`. The theorem
`kpEllipticPeriodSpan_eq` identifies it with the Schwartz–Bruhat functions
supported over regular elliptic $n$th powers. The assumptions are positive
rank and degree, a characteristic-zero nonarchimedean local field, a
central cocycle with values in $\mu_n$ and local splitting data for the
projection. The argument refines the neighborhood construction of
`KPFixedCentrePeriodicNeighborhood` and uses the coset expansion in
`Hecke.RenardTestDecomposition`.

## Refining one coset

Suppose $g$ has powers in a compact set modulo the centre and $K$ is a
compact open subgroup with $g^{-1}Kg\subseteq K$. For an open subgroup
$U$, `IsKPCompactModuloCentre.refine_coset` takes the subgroup of elements
$y$ satisfying

$$
  (g^i k)^{-1}y(g^i k)\in U\cap K\qquad(i\ge 0,\ k\in K).
$$

The conjugators lie in a compact set modulo the centre, so the tube lemma
gives a common neighborhood of one in this subgroup. It is open and lies
in $U\cap K$. It is stable under conjugation $y\mapsto x^{-1}yx$ for every
$x\in gK$, since left multiplication by $x$ takes $g^i K$ into $g^{i+1}K$.

## Passing to the full support

At each point $g$ of the support of the given test, regular ellipticity
implies compactness of the powers modulo the centre. Take a periodic
neighborhood $gK$ inside that support. For any test supported in this
neighborhood choose an open level of right invariance and refine it as
above. The expansion into left cosets of the refined level has each coset
inside $gK$. Its representative normalizes the level in the required
direction. Recurrence gives a period modulo the centre. Multiplying that
period by $2n$ makes it greater than one, divisible by $n$, and makes the
central factor an $n$th power. Thus `isKPEllipticPeriod_of_coset` applies
to each term. Compactness induction on the original support combines
these local results by clopen cutoffs. The reverse inclusion uses exponent
one in the support condition of each periodic test.

`kpEllipticPeriodSpan.finite` applies to an indexed family of distributions
with an arbitrary restriction on the indices. If only finitely many of the
restricted indices are nonzero on each generator, the same holds for any
one element of the span, by taking finite unions. The finite set may depend
on the test.
