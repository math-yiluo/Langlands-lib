# Scalar extension of enlarged apartment normalizer relations

`IsGaloisScalarExtension.normalizer_relation` transfers a relation between
two translates in a lower enlarged apartment to the corresponding upper
apartment. It uses the affine scalar-extension map on reduced coordinates
and the cocharacter direction multiplied by the ramification index. The
upper base point may have any central coordinate.

For a quasi-split group, the centralizer of the lower maximal split torus
is the maximal torus containing it. A rational normalizer element therefore
normalizes that maximal torus, and its extension normalizes the split
maximal torus upstairs. The reduced coordinate relation follows from
equivariance of the building map and injectivity of the upper apartment
map.

For the central coordinate, restrict an upper rational character first to
the base change of the lower maximal split torus. This restriction is the
base change of a character of the split torus. The norm character
restricts downstairs to the degree of the field extension times that
character. Applying the lower coordinate relation to the norm character
and using the norm-order formula gives the upper coordinate relation.
The field degree is nonzero and cancels. The upper central base
coordinate cancels on the two sides of the action formula.

The comparison uses Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), §7.9.2 for the embedding and §4.3.5 for the central action.
It supplies the transport of normalizer relations in the proof of
Lemma 14.8.3.
