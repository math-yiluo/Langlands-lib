# Two disjoint subsets of the indivisible relative roots

In the setting of [SU5RelativeRoots](SU5RelativeRoots.md), write $e_1,e_2$
for the ordered coordinate characters. The subsets in `Langlands.GroupScheme.SU5`
are

$$
S=\{e_1\},\qquad X=\{e_1-e_2,e_2+e_1\}.
$$

Here `short`, `minus`, `plus` denote the three displayed characters, in order.
The calculation tests the two choices of ambient root set for the predicates
of [ClosedRootSubsetStatements](../Rational/ClosedRootSubsetStatements.md).
It uses the five weights of the defining representation, so the same argument
works for every separable quadratic extension in the construction.

The cocharacter `chamber` has coordinates $(2,1)$. The pairing with the five
weights takes the distinct values $2,1,0,-2,-1$. Hence it is generic by the
weight difference description of the full root set. The pairings with the
three displayed roots are $2,1,3$, proving disjointness and positivity.
Each root is a difference of two weights and takes value one on the first
coordinate cocharacter. This rules out every integral multiple with multiplier
strictly greater than one, so each is indivisible.

`closed_S` and `closed_X` check closure among indivisible roots. Repeating a
summand produces a double. The sum of the two distinct elements of $X$ is
also a double, namely $2e_1$. Thus no sum within either set can be an
indivisible root. Positivity with the identity Weyl element gives `unipotent_X`.

The same $2e_1$ is an actual root, the difference of the weights on opposite
ends of the first plane. It pairs to two on the first coordinate cocharacter
and hence lies outside both sets. The lemmas `not_closed_S` and `not_closed_X`
use $e_1+e_1$ and $(e_1-e_2)+(e_2+e_1)$ respectively to prove the failure of
both closure conditions among all relative roots.
