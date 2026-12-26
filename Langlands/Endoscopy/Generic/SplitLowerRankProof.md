# From nilpotence index to commutator rank

The public lemma `SplitLowerRank.large_kernel` shows, over any field,
that if an endomorphism $f$ of a finite-dimensional space satisfies
$f^k=0$ and the dimension is strictly greater than $k$, then
$\dim\ker f>1$. If instead $\dim\ker f\le1$, rank–nullity for $f$ on
the image of $f^r$ shows that passage to the next power drops the rank
by at most one. Induction gives a positive rank at $k$, contradicting
$f^k=0$.

`splitLowerRank` applies this to $x$ on the defining space of dimension
$d>0$ with $k=d-1$. The antidiagonal Gram matrix is a unit. Its
transpose is itself in type B and its negative in type C, as seen by
reversing the indices. `skewRank` bounds the centralizer dimension $c$
by $2n+1\le 2c$ in type B and $2n<2c$ in type C. In both cases $n<c$.
By `PrincipalPatch.dimension` in
`Langlands.Endoscopy.Tempered.SplitOrbitPatchProof` the Lie algebra has
dimension $n+2n^2$, so rank–nullity gives the strict bound.
