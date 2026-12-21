# Diagonalizing the action on exchanged pairs

The proof of `SignedOrbitClassStatement` keeps each fixed basis vector.
For a moving index $j$ let $d_j=-1$ on the marked member of the pair and
$d_j=1$ on the other. Put
$$
 v_j=b_j+d_j c_j b_{\sigma j}.
$$
Since $d_{\sigma j}=-d_j$ and $c_jc_{\sigma j}=1$, the difference
$v_j-d_jc_jv_{\sigma j}$ equals $2b_j$. The resulting family spans,
and its cardinality is the dimension, so it is a basis.

Every group element acts on this basis by the stated characters. In
fact the action is trivial when $\eta(g)=1$. Otherwise $\eta(g)=-1$,
and substitution gives eigenvalue $d_j$ on the exchanged pair. For a
fixed vector the coefficient hypothesis gives the same rule.

`SignedOrbit.class_of_eigenbasis` reindexes the basis by a finite ordinal.
The coordinate action is diagonal, hence upper triangular. Applying
`FiniteRepresentation.ofRepresentation_eq_sum_characterClass_of_triangular`
and changing the sum back to the original index set gives `signedOrbitClass`.
