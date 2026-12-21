# Reindexing a family of weighted Lie rows

In the comparison after (6) of Waldspurger, *Le lemme fondamental pondéré
tordu*, §5.4, p. 155, the same class integrals can have two presentations,
one on the centralizer cover and another on the Lie side of the identity.
This module gives sufficient conditions to carry `LieDescentRow.Groups`
from the first presentation to the second, allowing all the types except
the local field to change.

`Coordinates` identifies two individual class integrals. An equivariant
Lie equivalence relative to a group isomorphism must carry one test
lattice to the other. A rational conjugation $r$ acting by a Lie
equivalence takes the image of the first point to the second. The given
measure-preserving equivalence of left quotients sends $[g]$ to
$[r\alpha(g)]$. Hence the conjugation disappears in the unit test at the
inverse translate. The reduced adjoint determinant is preserved by the two
Lie equivalences. In the real spaces the linear equivalence must push
forward the specified Haar measure. The vertex sets must correspond up to
translation at each quotient point. Since the Arthur weight uses only the
convex hull of this set, `weightTransport` with dilation and measure
multiplier one gives equality of the weights. Changing variables in the
integral proves `Coordinates.integral`.

`Identification` gives equality of scalars and a bijection of classes.
On faces with nonzero scalar it requires matching factors and coordinates
for the class integrals. On zero faces the weighted terms are zero without
these extra hypotheses. `Groups.reindex` uses the face and class
bijections and `Identification.term_eq` to rewrite the two finite sums
inside each fibre. The map to the group class is precomposed with the
inverse class bijection, and the averaging degree is unchanged.
