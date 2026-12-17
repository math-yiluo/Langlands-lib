# The affine Springer fibre of a monic polynomial

`Langlands.Ngo.LinearSpringer.PointRealizationStatement` gives the point
model in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §§3.6–3.6.1, printed pp. 45–46,
[doi:10.1007/s10240-010-0026-7](https://doi.org/10.1007/s10240-010-0026-7).

Take a field $k$, put $R=k[[t]]$, $F=k((t))$, and let $P$ be monic over $R$.
Write $B=R[z]/P$, $E=F[z]/P$. There exists a matrix $\gamma$ over $R$
of size $\deg P$, with characteristic polynomial $P$ and regular reduction.
There is an $F$-linear identification $\varphi:F^n\to E$ intertwining
$\gamma$ with multiplication by $z$. It induces a bijection
\[
  g\,\mathrm{GL}_n(R)\longmapsto \varphi(gR^n)
\]
from the affine Springer fibre on points to the set of $R$-lattices in $E$
stable under $B$. Regular points correspond precisely to lattices isomorphic
to $B$ as $B$-modules. The statement expresses this as an $R$-linear
isomorphism $f:B\to L$ satisfying $f(ab)=a f(b)$ for all $a,b\in B$.

The generic centralizer identifies with $E^\times$, and its cosets modulo
the integral centralizer identify with $E^\times/B^\times$. The latter
group acts by permutations of the spectral lattices. A representative
$u\in E^\times$ sends $L$ to $uL$, and under the bijection this agrees
with left multiplication on cosets by the corresponding centralizer matrix.

The representative can be constructed using the multiplication matrix of
$z$ on $B$. The point calculation uses regular reduction and the monogenic
presentation. It works without the separability and characteristic bounds
used in the geometric and discriminant calculations of §3.6.
