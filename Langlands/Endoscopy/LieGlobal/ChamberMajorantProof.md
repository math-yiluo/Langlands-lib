# A lattice majorant for torus translates

`chamberMajorant` proves `ChamberMajorantStatement`. This gives a
variant of the analytic bound in Waldspurger, *Le lemme fondamental
implique le transfert* (1997), §10.8, pp. 222–223, (2)–(3).

Write $y$ for the diagonally scaled row before multiplication by $q$,
$Y$ for its archimedean norm and $Z$ for the archimedean norm of the
original row. Choose $N=n[k:\mathbb Q]+1$. For the compact set of $q$,
`EqualAnalytic.exists_uniform_dominated` gives a common denominator $d$
and a bound $K$ on $(1+Y)^{(D+1)N}|\Psi(yq)|$. The finite components
of the row are unchanged by the diagonal. Thus any contributing $C$
belongs to $(d^{-1}\mathcal O_k)^n$.

`EqualAnalytic.exists_pos_le_norm_rowEmbedding` in dimension one gives
a positive lower bound $\delta$ for the archimedean norm of every
nonzero coordinate in this lattice. For each nonzero $C_i$ choose $j$
as in `controlledWeights`. Then $e^{x_j}\delta\le Y$, while
$\|C_i\|\le e^{-x_i}Y$. Together these give
$$1+Z\le L(1+Y)^{D+1},\qquad L=1+A(1+\delta^{-1})^D.$$
The estimate also holds for the zero row. Raising to the power $N$ and
using the uniform decay gives the majorant $L^N|K|(1+Z)^{-N}$ on the
lattice and zero off it. Its summability follows from
`EqualAnalytic.summable_latticeWeight`.
