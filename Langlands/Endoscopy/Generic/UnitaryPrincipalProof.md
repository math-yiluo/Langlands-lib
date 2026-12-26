# Normalizing a cyclic unitary basis

Take the triple from `UnitaryLowerRank.triple`. Cayley–Hamilton gives
$X^{n+1}=0$, so `regularString` applied over the quadratic field with its
conjugation gives a vector $v$ whose string matrix
$P=[v,Xv,\ldots,X^nv]$ satisfies
$$
 P^* J P = c J,\qquad c\ne0.
$$
Taking adjoints and using $J^*=\pm J$ shows $\bar c=c$. Determinants give
$\overline{\det P}\det P=c^{n+1}$, so $\det P\ne0$.

For each pair of indices $i<n-i$, set $s_i=1$ and $s_{n-i}=c^{-1}$.
At a middle index $2i=n$, take $s_i=c^i/\det P$. The determinant identity
ensures $\bar s_i c s_{n-i}=1$ also in this case. Thus
$Q=P\operatorname{diag}(s)$ satisfies $Q^*JQ=J$, and the determinant
of this equality gives invertibility. This produces a point of the
rational unitary group by `unitary_mem`.

Multiplication by $X$ shifts the rescaled columns with factors
$t_i=s_i/s_{i+1}$ and kills the last column. Comparing the matrix entries
gives $XQ=Q(\mathrm{upper}\ t)^t$, and all the ratios are nonzero.
