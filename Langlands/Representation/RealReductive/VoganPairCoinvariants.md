# Coinvariants of a module of a Harish-Chandra pair

This internal construction prepares the nilradical homology test for the
standard summands compared in Vogan, *Representations of Real Reductive Lie
Groups* (1981), Theorem 6.6.15, printed pp. 420–421. It applies to any
`StableIdeal`, a Lie ideal $U$ preserved by the group of the pair.

For a pair module $X$, `images` is the span $UX$ of values of operators
from the ideal. Compatibility of the two actions gives group invariance.
The commutator formula gives Lie invariance since $[a,u]$ again belongs
to $U$. The coinvariants $X/UX$ therefore inherit the actions of the same
pair. The quotient projection is a surjective intertwiner with kernel
$UX$, and the action of $U$ on the quotient vanishes.

Every intertwiner to a module with trivial ideal action descends since
its kernel contains $UX$. Equivariance is checked on representatives.
Applying this to the composite with a quotient projection defines `map`
on coinvariants. Finally suppose $X$ is projective for tests in a given
universe. An arrow from its coinvariants whose image lies in the range
of $p:T\to Y$ lifts through $p$ if the ideal acts trivially on $T$ and
$T,Y$ belong to that universe. Indeed precompose by the projection, lift
using projectivity, then descend the lift. This restricted lifting
property suffices for differentials between coinvariant modules.
