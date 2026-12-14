# Affine tests after extending the unitary group

Let $L/k$ be a field extension and let $B$ be an algebra with involution
and a finite basis over $k$. For an affine test algebra $R$ over $L$,
`unitaryTestEquiv` identifies points of the scalar-extended unitary scheme
with unitary elements of $(L\otimes_L R)\otimes_k B$. Keeping the first
tensor product gives the coefficient convention of the unitary spherical
fundamental lemma.

The proof adapts the scalar restriction argument of
`HarrisKottwitzRegularLocalModels` to the unitary group. First use
`RestrictedAffinePoints.pointsEquiv`, then `unitaryAffinePointsEquiv`,
then the coefficient isomorphism $R\simeq L\otimes_L R$. Naturality
follows from that of the first two comparisons and composition of the
coefficient maps on the underlying algebra.

For $B$ the centralizer algebra of a similitude,
`unitaryCentralizerTestEquiv` composes this equivalence with
`unitaryCentralizerPointsEquiv`. It gives the unitary centralizer of the
extended unit directly in the ambient algebra. Its naturality identity
is the change of coefficients formula on those ambient units.
