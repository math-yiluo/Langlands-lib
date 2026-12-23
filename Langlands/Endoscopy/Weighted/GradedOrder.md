# Changing the extremal weight in the order of a single wall

`RankOne.GradedOrderStatement` is a local algebraic and valuation argument
for the independence and integrality in Arthur, *The local behaviour of
weighted orbital integrals*, §3, p. 238, around (3.4)–(3.5). It uses the
parameter in [FilteredPole](FilteredPole.md) for the modified weights of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. The comparison concerns the same displacement and a
change of norm by a real power. Reversal of the root in (3.5) is a
separate question.

Let $D$ be a [graded law](GradedLaw.md) over a nonarchimedean local field
$F$ with the norm given by `LocalGalois.localNormedField`. Write $Δ_t$ for
its displacement. Let $v$ be a finite polynomial vector on $F^n$ with
$v(0)\ne0$, using the maximum norm. The natural number $k$ defined by
`D.poleOrder` as the infimum of the set of pole orders satisfies
`Pole` for $Δ$ and $v$. This uses the filtration of $D$ and the unique
order in `FilteredPoleStatement`.

Suppose $r\ge0$ and $\|v(x)\|^r$ is the norm of a field element for each
$x$. Then $kr$ is a natural number. Moreover, any finite vector function
$g$ having a pole for the same displacement and satisfying
$\|g(x)\|=\|v(x)\|^r$ has order $kr$. In the application $r$ is a ratio
of weight evaluations on the wall direction. The first conclusion allows
a weight for which one knows only the range of its height exponential.

Here is the valuation argument behind the statement. Choose $z$ where
the leading coefficient vector in the pole identity is nonzero. For a
comparison use a common such $z$, possible over the infinite field by
multiplying two nonzero coordinate polynomials. The determinant of
$1-A(t)$ is a nonzero polynomial, so for all sufficiently small nonzero
$t$ the filtered inverse gives $x_t$ with $Δ_t(x_t)=z$. The nonvanishing
numerator and denominator unit at zero have locally constant norm, hence

$$
 \|v(x_t)\|=C\,\lvert t\rvert^{-k},\qquad C>0.
$$

For a uniformizer $ϖ$, the quotient of the values at $t$ and $ϖt$
raised to $r$ is $\lvert ϖ\rvert^{kr}$. It is a nonzero field norm,
so $kr$ is an integer and nonnegativity gives the first conclusion.
For $g$ of order $l$, the same quotient of its norms equals
$\lvert ϖ\rvert^l$, proving the comparison.
