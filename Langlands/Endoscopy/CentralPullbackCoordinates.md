# Equivariant representatives on the central quotient

`Langlands.Endoscopy.RationalPullback.Central.coordinates` proves
[`CoordinatesStatement`](CentralPullbackStatement.md#coordinatesstatement).
This is the coordinate correspondence for the [section model](CentralPullback.md)
of square integrability modulo the centre. Write $Y=\Gamma\backslash G$,
$s:Q\to Y$ for the section of $\pi$, and $c:Y\to A$ for its chosen
central factor, so $s(\pi y)c(y)=y$. The phase is $p(y)=\chi(c(y))$.

## Recovering the character

If $yz=yw$ for $z,w\in A$, take $y=\Gamma g$. Centrality gives
$\Gamma zg=\Gamma wg$. The defining relation on cosets then gives
$(zg)(wg)^{-1}=zw^{-1}\in\Gamma$. Since $\chi$ is trivial on
$A\cap\Gamma$, `chi_eq_of_rightTranslate_eq` gives $\chi(z)=\chi(w)$.

Apply this to $s(q)z$. Its projection is $q$, so its chosen factor has
the same effect on $s(q)$ as $z$ does. This proves `phase_translated`,
namely $p(s(q)z)=\chi(z)$. Taking $z=1$ gives `phase_repr`, and using
$c(y)z$ as the factor for $yz$ gives `phase_rightTranslate`. Thus

$$p(s(q))=1,\qquad p(yz)=p(y)\chi(z).$$

## Pointwise reconstruction

For a left $\Gamma$-invariant function $\phi$ satisfying
$\phi(zg)=\chi(z)\phi(g)$, let $\bar\phi$ denote its descent to $Y$.
By centrality, $gz=zg$, so `onQuotient_rightTranslate` gives
$\bar\phi(yz)=\chi(z)\bar\phi(y)$. Substituting the chosen factorization
of $y$ proves `extend_restrict`,

$$\bar\phi(y)=p(y)\bar\phi(s(\pi y)).$$

Conversely, `existsUnique_restrict` pulls $y\mapsto p(y)f(\pi y)$ back
along $g\mapsto\Gamma g$ for any $f:Q\to\mathbb C$. This ensures left
$\Gamma$-invariance. The phase law and $\pi(yz)=\pi(y)$ give the required
transformation by $\chi$. Evaluating on $s(q)$ gives $f(q)$ since the phase
there is one. The reconstruction formula determines the value at every
$\Gamma g$ and hence proves uniqueness on $G$.

## Passing to classes

Fix any measurable structure and measure $\nu$ on $Q$. For a fixed $\phi$,
`Represents` requires equivariance and almost-everywhere equality of
$f=\bar\phi\circ s$ with a vector $v\in L^2(Q,\nu)$ viewed as a function.
This equality transfers `Lp.memLp v` to $f$ by `memLp_congr_ae`. Conversely,
for equivariant $\phi$ with `MemLp f 2 ν`, `MemLp.toLp` supplies a vector
whose representative agrees with $f$ almost everywhere. `Lp.ext` identifies
any other such vector with it.

Finally, apply the pointwise construction to the function selected by the
coercion of any $v$ to $Q\to\mathbb C$. Its extension restricts to that
function everywhere, which suffices to represent $v$. The vector determines
section values only up to null sets. All integrability tests take place on
$Q$, so this argument needs neither a measure on $Y$ nor measurability of
$s$.
