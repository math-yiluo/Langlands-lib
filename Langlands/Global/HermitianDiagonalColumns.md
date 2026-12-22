# Compact bounds from the columns of an isometry

For a basis $b$ of $D^I$ over the rationals, `diagonalBasisOver` is the
basis after scalar extension to $S$, using `diagonalTensorEquiv` to
distribute extension over the coordinates. Its columns are $1\otimes b_j$.

`exists_compact_diagonalIsometriesOver` concerns a finite dimensional
rational algebra with involution, unit diagonal coefficients and a
Hausdorff topological rational algebra $S$ that is commutative. The
isometries taking all these columns into a common compact set lie in a
compact subset of the isometry group. Indeed, `Basis.constr` sends the
compact product of allowed columns continuously to the endomorphism ring.
Writing $P$ for the extended pairing and $d_i$ for the extended diagonal
coefficients, the inverse satisfies

$$ (g^{-1}x)_i=d_i^{-1} P(g e_i,x), $$

where $e_i$ is the coordinate vector with entry one. This follows from
pairing invariance and $P(e_i,y)=d_i y_i$. Applying the formula to the
extended basis gives a continuous reconstruction of inverse columns from
the forward endomorphism. Both directions therefore lie in compact sets.
The closed embeddings `isClosedEmbedding_pairingIsometryGL` and
`Units.isClosedEmbedding_embedProduct` give the compact bound in the group.

`exists_compact_diagonal_columns` applies the result at the real and finite
adelic factors to the projections of a single compact set of adelic vectors.
