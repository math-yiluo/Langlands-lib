# Inversion and bounds on singular squares

In `Langlands.KazhdanPatterson.KPArchRadial`, `singularMatrix U V s` is
the transpose of $U D(s)V$ for complex unitary matrices $U,V$ of size $k$
and real diagonal $D(s)$. Its squared singular values are $s_i^2$ in the
sense of `HasSingularSquares`. Conversely, if $s_i>0$ and $T$ has these
squared singular values, `HasSingularSquares.exists_singularMatrix`
produces such $U,V$.

This factorization follows from the defining diagonalization
$T^{\mathsf t}(T^{\mathsf t})^*=UD(s^2)U^*$. Take
$V=D(s^{-1})U^*T^{\mathsf t}$. The diagonalization gives $VV^*=I$,
and multiplication by $UD(s)$ recovers the transpose. The inverse of
the original matrix is `singularMatrix` with parameters $V^{-1},U^{-1},s^{-1}$.
Applying the construction to positive square roots gives
`HasSingularSquares.inv`, with reciprocal squared singular values.
A direct Gram matrix computation gives `HasSingularSquares.mul_unitary`.
The determinant of the Gram matrix shows that positive squared singular
values imply invertibility.

`singularBox k a b` consists of matrices with a tuple of squared singular
values in $[a,b]^k$. For $a>0$, `isCompact_singularBox` realizes the set
as a continuous image of the product of two compact unitary groups and
that box of tuples, by taking square roots before applying `singularMatrix`.
Compactness of the unitary group comes from `Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup`.
This gives compact subsets of the invertible locus for support estimates.
