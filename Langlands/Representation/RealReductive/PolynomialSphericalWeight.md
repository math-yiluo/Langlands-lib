# Spherical bounds with polynomial losses

For Iwasawa coordinates $d$ and real $r$, `polynomialXi d r` is the function

$$
 W_r(g)=\Xi_d(g)(1+\sigma(g))^r,
$$

where $\sigma$ is Cartan length. It is positive. For a real reductive group
of inner type and $r\ge 0$, `polynomialXi_translate` proves uniform two-sided
comparison under left and right translations through compact sets.
`polynomialXi_memLp` proves that its restriction to the zero group belongs to
$L^p$ for every real $p>2$ and every Borel Haar measure there.

These are consequences of the estimates in `SphericalXiWeightTranslation`,
`CartanShellDecay` and `CartanShellVolume`. They allow polynomial losses
in a spherical majorant for the coefficient criterion of Knapp,
*Representation Theory of Semisimple Groups* (1986), Theorem 8.53(a),
printed p. 260.

For translation, use the estimate for $\Xi$ at weight exponent zero. Bound
$1+\sigma$ under multiplication by elements of the given compact sets and
their inverses, and raise the result to the power $r$.

On the Cartan shell $j\le\rho(H)\le j+1$, the normalized chamber elements
$H/(j+1)$ belong to a single compact set by the compactness argument for shell
steps in `CartanShellDecay`. Cartan length on exponentials of the noncompact
part is positively homogeneous in the exponent, by the trace form formula.
Compact factors do not affect it. Thus $1+\sigma(g)\le B(j+1)$ on the shell.

Choose $2<a<bp$ and $0<b<c<1$. The shell has mass at most $C e^{aj}$
and $\Xi$ is bounded there by $D e^{-cj}$. The sequence
$(j+1)^r e^{-(c-b)(j+1)}$ tends to zero, hence is bounded. Consequently
$W_r$ on shell $j$ is bounded by a constant times $e^{-bj}$. The shell
integrability lemma of `SphericalXiShellBounds` applies because $a-bp<0$.
