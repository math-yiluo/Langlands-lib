# Two finite sets of changes at an essential point

This refines the [cycle criterion](CycleDetection.md) for the character
rows used in the regular inversion of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92.
The reductions below follow from finite abelian group theory, local
duality and the comparison of relative factors.

Fix an essential point $p$, an enclosing torus $T$ for its full twisted
centralizer $A$, and a nonempty collection of rows through $p$. Take
$n>0$ such that the $n$th power of the twist is geometrically inner.
`CycleTests` requires changes indexed by two finite sets at this point.
The point, rows and matching loci themselves need not form finite sets.

## Component changes

For each of the [finite test points](ComponentLifts.md) of the fixed dual
of $T$ and each starting row, `ComponentChanges` asks for a row in the
collection related to it by a change of the Weil cycle. The projection is
adjoint on classes and sends the changing cycle to that point. The
character formula for this projection yields the corresponding Tate
shift. Since the test components generate the component group, all
shifts from $T$ follow.

## Changes on subgroups of prime order

`PrimeSample` takes a [prime test point](PrimeSeparation.md) and a
transporter. The associated class in $H^1(F,A)$ is nontrivial by the
rational conjugacy test. The power condition on the conjugator implies
that its class is killed by a prime dividing $n$, so that prime is its
order. The cyclic subgroup it generates is called its line.
`primeLines` is the set of such subgroups. This set is finite since
$H^1(F,A)$ is finite. Choose one sample for each line.

`LineChanges` requires one dual change for each chosen sample, usable
from every starting row, with nontrivial pairing value at that sample.
A character trivial on another generator of the same line would be
trivial on the entire line. Hence the chosen change detects every other
sample on the line. Conversely a change at a prime test point detects
any choice of transporter at that point by independence of the pairing.
Thus `LineChanges` is equivalent to `PrimeChanges`.

`CycleTests.characters` combines the two conditions using the prime
separation criterion. For an inner twist, `cycleTests_of_inner` takes
$n=1$, for which there are no lines to test. The root comparisons and
the maps and identities of complexes in the changes remain hypotheses.
