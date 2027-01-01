# Central height cuts on stable auxiliary tests

Arthur, *A stable trace formula III*, p. 8 and §3, pp. 28–30 and 39–41, uses auxiliary central characters in (3.2′) and a sum of products with one exceptional local factor in (3.12′). A local condition on individual height fibres has to give support control as the other factors vary. This module gives a sufficient condition for the exceptional factor. It is a derived construction for the stable auxiliary spaces of `LocalAuxiliaryHeight`.

Let $H$ be the auxiliary chart and write $h$ for its height, $B$ for the height group and $d$ for the linear part. Write $Z^+$ for `Z.lifts`, the inverse image of the prescribed central subgroup. For any map $q$ on $B$ and set $U$ in its codomain put
$$
 T=\{y\in B\mid q(y+d(z))\in U\text{ for some }z\in Z^+\}.
$$
`ambientCut` is the complex linear endomorphism of `H.tests` multiplying by $1_T(h(x))$. Intersecting an original compact open level with the chart kernel gives a common level for the cut. Each slice is multiplied by the constant $1_T(y)$, so remains in the auxiliary test space. Translation by $Z^+$ preserves $T$, hence the cut preserves inverse character equivariance (`ambientCut_equivariant`).

`ambientCut_slices` passes the scalar through the quotient map. Suppose a set of regular arguments separates the stable quotient of each slice, and every nonzero evaluation of the original family on that set has parameter height in $T$. Then `ambientCut_preserves` gives equality of the two families of stable classes. Indeed, on a discarded slice, a regular argument at a different height gives zero by the slice evaluation formula. An argument at the same height gives zero by hypothesis. Separation makes the discarded class zero.

On totally disconnected auxiliary points, `ambientCut_ac` preserves almost compactness for any full chart $D$ whose height determines $h$. Take the image of $h^{-1}(T)$ under the full height. Its preimage equals $h^{-1}(T)$, so the same cut is scalar on every full slice.

For `ambientCut_support`, let $p$ map $B$ to a topological space and suppose $p(y+d(z))=p(y)$ for $z\in Z^+$. Assume for every compact $K$ that
$$
 h(\widetilde M'_v)\cap p^{-1}(K)\cap q^{-1}(U)
$$
is finite, where the first set denotes the attained heights on the auxiliary group. For an equivariant input, the closed support of the cut over $K$ for $p\circ h$ lies in $Z^+ C$ for some compact $C$. To see this, `slice_support` bounds the closed support on each slice modulo the projection kernel, using openness of the fibre and the auxiliary test condition. Local constancy also makes $h^{-1}(T)$ closed. Every point of the cut support over $K$ can therefore be translated by $Z^+$ to one of the finitely many indicated slices, staying in the original support by equivariance. Take the union of the compact bounds on these slices and absorb the projection kernel into $Z^+$. This proves membership in `heightSupport`. The finiteness and regular evaluation hypotheses still require verification for particular choices of the two maps.
