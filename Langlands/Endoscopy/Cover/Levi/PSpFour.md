# The two orbit maps for PSp₄

`PSpFourExampleStatement` is the calculation of T. Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. 148 (2026),
§6.5, p. 1285, with the sum over fibres from Fact 6.1.7(2), p. 1280
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Use the article's character lattice $X^*(S)=\mathbb Z^2$ with positive roots
$e_1,e_2,e_2-e_1,e_2+e_1$. These are coordinates on the adjoint character
lattice. The statement starts from this root system. It does not construct a
matrix realization of $\mathrm{PSp}_4$. For each simple Levi root $\alpha$,
remove $\{\alpha,-\alpha\}$ and take the sets $\{x,s_\alpha(x)\}$, where
$s_\alpha(x)=x-h(x)\alpha$. This computes orbits of the rank-one Weyl group
without counting a fixed root twice.

`OrbitCalculation` includes involutivity, stability of the complementary roots,
the fixed lattice $\mathbb Z b=X^*(M_{\rm ab})$ in $X^*(S)$, and a surjective
restriction $z$ with kernel $\mathbb Z\alpha$. This last lattice is saturated,
so the quotient gives the character lattice of the connected centre. For
$\alpha=e_1$ use $h(x,y)=2x$, $b=e_2$ and $z(x,y)=y$. For $\alpha=e_2-e_1$
use $h(x,y)=y-x$, $b=e_1+e_2$ and $z(x,y)=x+y$. Thus the first reflection
changes the sign of the first coordinate and the second exchanges coordinates.

| Levi root | Positive orbit | Restriction | Sum in $X^*(S)$ |
|---|---|---|---|
| $e_1$ | $\{e_2\}$ | $1$ | $e_2$ |
| $e_1$ | $\{e_2-e_1,e_2+e_1\}$ | $1$ | $2e_2$ |
| $e_2-e_1$ | $\{e_1,e_2\}$ | $1$ | $e_1+e_2$ |
| $e_2-e_1$ | $\{e_1+e_2\}$ | $2$ | $e_1+e_2$ |

The assertion includes the negative orbits and checks injectivity on all four
orbits in each case. The first Levi has equal restrictions but distinct sums.
The second has distinct restrictions but equal sums. `restriction` uses the
integer average of the restrictions on a finite set. The statement requires
that it equal the restriction of **every** member on each actual orbit. For
each central weight the sum of the orbit labels in its fibre is required to
equal the sum over all complementary roots with that restriction.
