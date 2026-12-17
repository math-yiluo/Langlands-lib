# A first jet through a point of a smooth chart

The interpolation in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), Lemma 4.7.2, pp. 64–65, uses the
first infinitesimal neighbourhood of a point of the curve. This module
constructs a length-two test for that interpolation and lifts it to a chart.

Let $X$ be smooth of relative dimension one over a field $k$, let
$g:U\to X$ be smooth, and let $x$ be a $k$-point of $U$. With
$D=k[\varepsilon]/(\varepsilon^2)$, the theorem
`Langlands.Ngo.Hitchin.exists_dualNumber_jet` produces a $k$-morphism
$j:\operatorname{Spec}D\to U$ reducing to $x$ for which $g\circ j$ is a
closed immersion. This applies in particular to étale charts.
The lemmas `finrank_dualNumber` and `finite_dualNumber` give dimension two
and finiteness over $k$ using the linear equivalence $D\simeq k\times k$.

Choose a formal disc at $g(x)$ by `smoothCurveFormalDisc`, using the
identity base change. Sending a power series in $t$ to its constant term
plus its linear coefficient times $\varepsilon$ is a surjective ring map
to $D$. It preserves constants, reduces to evaluation at zero and kills
$t^2$. The induced map from $k[[t]]/(t^2)$ is still surjective, so on
spectra it gives a closed immersion into the second truncation of the
disc. The truncation maps by a closed immersion into the base-changed
curve, which projects isomorphically to $X$. This gives the desired jet on
$X$. Finally the kernel of $D\to k$ has square zero, so smooth lifting
(`exists_lift_of_pow_eq_bot`) extends $x$ over this jet to the required $j$.
