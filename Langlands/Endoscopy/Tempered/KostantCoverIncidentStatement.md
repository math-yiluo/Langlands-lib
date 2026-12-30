# The incident representative of a projected rational Kostant point

This is a derived criterion for using the orbit identification (‡) of
AGIKMS, Appendix D.5, p. 190, in the splitting factor calculation of
Lemma D.3.1. The contraction of the Kostant slice is applied on the
simply connected cover, as in `RationalKostantRayStatement`. A central
summand in the target vanishes under the same dilations.

`Langlands.Endoscopy.Tempered.KostantCoverIncidentStatement` uses a
characteristic-zero nonarchimedean local field $F$ and its separable
closure $K$. Let $G,H$ be affine groups locally of finite type, with $G$
connected reductive. Take an ordinary context with both ambient groups
$G$, ordinary data $E$ and a row $r$. Take a diagram at $(r.y,x)$ with
target $x$, assume $E$ relates $r.y$ and $x$, and let $b$ be a factor
choice. Write $f$ for the differential of the map from the derived cover
to $G$. As in `KostantCoverFactorStatement`, take the pinning scaled by
the principal coefficients, a regular Cartan point, and a rational
Kostant vector $Y$ on the cover for that Cartan point. Assume that $G$
centralizes $x-f(Y)$ as a group scheme.

Then $b.I=1$ and the lowering vector of the scaled pinning descends to a
rational vector $Y_0$ on the cover with the following property. Let
$s\in F^\times$ satisfy $s^{2n}\to 0$ and let $N$ be rationally conjugate
to $f(Y_0)$. Suppose the only possible index $j$ for which
$$
 N\in\overline{\{s^{2n}\operatorname{Ad}(g^{-1})X_j
                 \mid n\in\mathbb N,\ g\in G(F)\}}
$$
is $\ell$, where $X_j=r.X.\mathrm{point}(j)$. Then $X_\ell$ is rationally
conjugate to $x$. If $E.\Delta(r.y,-)$ is constant on the rational orbit of
$x$, its values at $X_\ell$ and $x$ agree. The orbit condition on $N$ and
the uniqueness of the incident index are hypotheses.
