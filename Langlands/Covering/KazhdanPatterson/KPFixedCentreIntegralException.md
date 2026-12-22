# Integral cancellation for exceptional members

This is a refinement of the two-place argument in `KPFixedCentreEllipticEscape`,
using the character identity of `KPFixedCentreFibreRelation`.
For a member $X$ missing just $b$, let $W_X$ be the members missing exactly
$b,w$ and having the same local type as $X$ at $b$, with the star conditions
in `doubleExceptions`.

`HasIntegralCancellation` at $w$ requires a local splitting topology and
Haar measure for which the isotypic character of $X$ is detected on regular
elliptic powers and a fixed sum of characters drawn from $W_X$ agrees there
with a strictly negative integer multiple of that character. Repetitions are
allowed. Each Schwartz–Bruhat test, even with unrestricted support, has only
finitely many nonzero summands. The equality is required only on tests supported
on the elliptic power locus.

`integralExceptions` keeps those $X$ with this cancellation for which $W_X$
fails `HasFiniteEllipticTypes` at $w$. `HasFiniteIntegralExceptions` requires
finite elliptic types at $b$ on this smaller family. It follows by restriction
from `HasFiniteExceptionalTypes`.

Given common comparisons, the transfer hypotheses at the two free places,
essential square integrability at both places, and unitarity of the centre,
`HasCommonEllipticComparisons.lift_of_integral` deduces a full member from
this weaker finiteness condition. Suppose no full member exists. Choose a
test detecting the target at $b$ and annihilating all the retained exceptions.
Selection produces a member $X$ detected by this test and matching outside
$b$. Apply `fibreRelation` to $X$ with variable place $w$ and use `integral`
to remove equivalent copies. Every contributing inequivalent type detected
on elliptic powers comes from $W_X$, by agreement away from $w$ and the
star-value criterion for nonvanishing traces. Thus $X$ has the required
cancellation. Since it survived the test at $b$, $W_X$ must have finite
elliptic types at $w$. A second test at $w$ then annihilates all summands
while detecting the character of $X$, a contradiction.
