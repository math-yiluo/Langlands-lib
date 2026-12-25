# Descent and fibers for the signed twist on general linear groups

`signedDescent` proves `SignedDescentStatement` by applying the algebra
involution calculation in `involutionDescent` on a set supplied by
`spectralNeighborhood`.

Put $A=M_n(E)$ over $F$. The signed antidiagonal $J$ has inverse $J^t$,
is fixed by $\sigma$ and has scalar square. Hence
$a(X)=J\sigma(X)^tJ^t$ preserves the identity and reverses products.
Applying it twice gives conjugation by the scalar matrix $J^2$ since
$\sigma^2=1$, so $a$ is involutive. The formula for `glTwist` gives $a(g)=\theta(g)^{-1}$ for
units. Their inclusion into $A$ is an open embedding by completeness of
finite dimensional normed algebras over $F$.

Give an algebraic closure of $F$ the extended ultrametric from the spectral
norm. Use the matrix of left multiplication in an $F$-basis of $A$ to
represent $H$ via $\iota$. This representation is continuous by finite
dimensionality and the embedding hypotheses. Since $2$ is nonzero,
`spectralNeighborhood` applies at radius $\lVert 2\rVert$. If
$\iota(m)-1$ is nilpotent, its image under the left multiplication algebra
homomorphism is nilpotent too. Therefore the resulting invariant clopen
set contains every required unipotent element. Its spectral bound gives
`involutionDescent` the remaining hypothesis for the pushforward and
fiber formula, with exponent the dimension of the fixed subspace of $a$.
