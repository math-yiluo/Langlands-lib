# The diagonal relation on objects of the disc product

This is the object calculation associated to the diagonal action in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–85.

For a presentation of the arrows of a functor to a groupoid,
`ArrowPresentation.orbits` relates objects when a presented arrow exists.
The arrow bijection identifies this condition with isomorphism of their
images. Under essential surjectivity `orbitEquiv` identifies the quotient
of objects with the isomorphism classes in the target by the original
object map.

For the smooth separated curve, test algebra over a perfect field, marked
disc data, groups, invariant map, reference pair and frame bijections of
`DiscQuotient`, `diagonal_orbits_iff` gives the following test for two
objects $(M,B)$ and $(N,B')$ to be related. There must be one tuple $L$
of local Picard modifications satisfying both conditions.

* The contracted product of $B'$ with the gluing of $L$ is isomorphic to $B$.
* There is an arrow from the translate of $M$ by $L$ to $N$.

Indeed a class of local arrows exists exactly when it has a representative.
The representative specifies $L$, its comparison with the difference
torsor and the indicated local arrow. `compare_difference_iff` moves
$B'$ across the comparison using the inverse and counit of tensor
translation. This explains the opposite directions of translation in the
two factors. This test is for the translation obtained by framed gluing.
It contains no assertion about the topology of a reduced quotient.
