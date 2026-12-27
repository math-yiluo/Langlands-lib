# The geometric kernel in split norm coordinates

This is the split calculation for Mœglin–Waldspurger, volume I,
III.2.2 (2)–(3) and the final pullback, pp. 323–324. After splitting,
a norm from a finite separable extension multiplies the coordinates
indexed by embeddings. The lemma treats these product equations over
every commutative algebra $R$ over a field $k$.

Let $J$ index the blocks, $I$ the target coordinates, $M$ the rows,
and $S_{jm}$ the embedding coordinates. These are finite sets. Choose
$j_0\in J$ and $e_{jm}\in S_{jm}$. For an abelian group $T$, let
$i:T\to(R^\times)^I$ and $\varphi:(R^\times)^I\to(R^\times)^M$
be homomorphisms. The application uses the embedding of the base torus
and the simultaneous monomial map. The subgroup `solutions` consists of
triples $(t,x,y)$ with
$$
 i(t)=\prod_j x_j,\qquad
 \varphi(x_j)_m=\prod_{s\in S_{jm}} y_{jms}.
$$
Here $x_j\in(R^\times)^I$ and $y_{jms}\in R^\times$.

`SplitNormKernelStatement` asserts that projection to $T$ is surjective
and gives a multiplicative equivalence with $T$ times the $R$-points
of the Laurent group scheme on the finite set `Free`. The two components
are prescribed. The first remembers $t$, and the second, in Laurent
coordinates, remembers $x_j$ for $j\ne j_0$ and $y_{jms}$ for
$s\ne e_{jm}$. Thus on the kernel the free coordinates alone give all
the points of the same split torus. The statement includes connectedness
of the underlying scheme of this torus. The formulas for the coordinates
use only projections, so for functorial input they commute with change of
coefficient algebra. The theorem is stated algebra by algebra.

This calculation includes a single norm block and the product of any
nonempty finite family. It starts with the equations after splitting.
Descent and identification with a given unsplit model are separate issues.
