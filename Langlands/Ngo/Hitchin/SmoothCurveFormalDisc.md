# Formal coordinates at rational points of smooth curves

`Langlands.Ngo.Hitchin.smoothCurveFormalDisc` proves
`SmoothCurveFormalDiscStatement` from `Langlands.Ngo.Hitchin.JetInterpolation`.
Given a curve smooth of relative dimension one over $k$ and a point $x$
over $t\colon\operatorname{Spec}K\to\operatorname{Spec}k$, it constructs
`δ : FormalDisc X t` with `δ.point = x`. The field $K$ is arbitrary.

The motivation is the restriction to truncated local rings at geometric
points in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), proof of Proposition 5.7.2, p. 103
(`ngo-2010-fundamental-lemma-published`, PDF SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The theorem supplies the local coordinates for such restrictions. Surjectivity
of interpolation by global sections is a separate assertion.

## Construction on an affine chart

The pair $(\mathrm{id},x)$ defines a section $s$ of the projection
$f\colon Y=X_K\to\operatorname{Spec}K$. Smoothness of relative dimension
one persists under base change. In `existsChart` take an affine chart
$\operatorname{Spec}A\hookrightarrow Y$ around the image of $s$ as in the
definition of `SmoothOfRelativeDimension`. The corresponding open of
$\operatorname{Spec}K$ is the whole scheme since it contains its unique point.
Identifying its global sections with $K$ gives a standard smooth map
$a\colon K\to A$ of relative dimension one. The section factors through the
chart and gives $b\colon A\to K$ with $b\circ a=\mathrm{id}$.

In `existsCoordinateMap`, `exists_etale_mvPolynomial` gives a factorization
of $a$ through an étale map $j\colon K[T]\to A$. Write $c=b(j(T))$. Map
$K[T]$ to $K[[z]]$ by constants and $T\mapsto z+c$. This agrees modulo
$(z)$ with $b\circ j$. Thus $b$, followed by constants and reduction modulo
$(z)$, is a map of $K[T]$-algebras. In `liftPoint`, formal smoothness of
$A$ over $K[T]$ and $(z)$-adic completeness of $K[[z]]$ give a lift via
`Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`. The resulting
$g\colon A\to K[[z]]$ takes $a(r)$ to the constant series $r$, has constant
coefficient map $b$, and sends $u=j(T)-a(c)$ to $z$.

## Closed immersions at finite order

`surjectiveTruncation` proves by induction that each series $y$ is congruent
to some $g(w)$ modulo $z^m$. This holds for $m=0$ since $z^0=1$. For the
step, write $y=y_0+zy'$ and approximate $y'$ by $g(w')$ modulo $z^m$.
Then $g(a(y_0)+uw')$ agrees with $y$ modulo $z^{m+1}$.

In `existsDisc`, compose $\operatorname{Spec}g$ with the open immersion of
the chart. At each order the surjection just proved gives a closed immersion
into the chart, hence a preimmersion into $Y$. Its range is closed by
`closedRangeTruncation`. At order zero it is empty. For $m>0$ the equality
$V(z^m)=V(z)$ in $\operatorname{Spec}K[[z]]$ identifies the range with that
of $s$, since $(z)$ is the kernel of the constant coefficient map. The
section $s$ is a closed immersion by `isClosedImmersion_of_comp_eq_id`
over the one-point base. This works without a separatedness hypothesis on
$Y$. A preimmersion with closed range is a closed immersion.

The formula for $g\circ a$ gives `FormalDisc.over`, and evaluating at $z=0$
gives $s$. The second pullback projection sends this section to $x$, as
required by `FormalDisc.point`.
