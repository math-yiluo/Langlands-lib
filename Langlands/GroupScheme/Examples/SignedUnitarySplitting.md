# Splitting the signed unitary group

Let $E/F$ be quadratic with nonidentity automorphism $c$. For each dimension
$d$, `SignedUnitary.splittingIso` gives an isomorphism from the base change
of the signed unitary scheme to $\mathrm{GL}_{d,E}$. It uses the same two
embeddings of $E$ as `QuasiSplitUnitary.tensorSplit`.

Over an $E$-algebra $R$, the two projections of $E\otimes_F R$ to $R$
carry conjugation to exchange of factors. The signs of the adjoint belong
to the base ring. Hence on matrix pairs the involution exchanges the two
matrices and takes the signed transpose of each. Projection onto the first
matrix gives the equivalence `pointsSplitting`, whose inverse supplies the
signed transpose of the inverse matrix as the second component. On global
sections this projection is natural in the test scheme, so the equivalence
represents an isomorphism of group schemes.

For an $E$-scheme $T$ and an invertible matrix over its global sections,
`splittingIso_inv_matrix` identifies the inverse image under this isomorphism
with the inverse of `basePointsEquiv` on that matrix. Applying the point
equivalence to both sides reduces the identity to the inverse point formula.

`isConnectedReductive` adapts the descent argument of
`QuasiSplitUnitaryReductiveProof`. Smoothness descends along the faithfully
flat quasi-compact field extension. Affineness follows from the unitary
scheme model and connectedness from surjectivity of the projection from
the connected base change. Factoring the geometric base change through
an embedding of $E$ into an algebraic closure of $F$ identifies it with a
general linear group, whose unipotent radical is trivial.
