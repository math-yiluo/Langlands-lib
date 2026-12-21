# A long string adapted to the form

Let $F$ have characteristic zero, let $\sigma$ be a field endomorphism and
write $B(v,w)=\sigma(v)^t b w$ for an invertible matrix $b$. Suppose that
$X,H,L$ satisfy
$$
[X,L]=H,\qquad [H,X]=2X,\qquad [H,L]=-2L
$$
and $X,H$ are skew for $B$. Suppose $X^{n+1}=0$ but $X^n\ne0$, and that
the underlying space has dimension $n+1$, or dimension $n+2$ with $n>0$.

`RegularStringStatement` gives a vector $v$ and a nonzero scalar $c$ with
$$
 B(X^iv,X^jv)=\begin{cases}(-1)^i c & i+j=n,\\ 0 & i+j\ne n.\end{cases}
$$
The formula holds for all natural $i,j$. In particular the first $n+1$
vectors have nonsingular Gram matrix.

This is auxiliary linear algebra for identifying regular nilpotent orbits
in the generic coefficient calculation of AGIKMS D.1.2 and D.3. The
endomorphism accommodates both quadratic conjugation and the identity.
