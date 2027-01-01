# Line traces of correlations on the split quotient

Let $p:H\to\Lambda\backslash H$ denote projection. For functions indexed
by lists of tame letters, `SplitTranslationAction` records pointwise
identities for argument translations $R$. The trace letter at $w$, after
multiplication by $1/\sqrt{q_w}$, gives the sum of translations by $x_w$
and $y_w$. The determinant letter and its inverse translate by $x_w y_w$
and $(x_w y_w)^{-1}$ respectively.

For compactly supported continuous tests $f_l$ on the quotient, a fixed
test $g$ and a measure $\nu$, `splitQuotientCorrelation` at the mixed
word $l$ is
$$
  \operatorname{tameScale}(q,l)
  \int f_{\operatorname{tameLetters}(l)}(z)\,\overline{g(z)}\,d\nu(z).
$$
Suppose the translation identities hold with $R$ given by right
translation, the quotient has `SplitCoordinates` of degree $D$, and
$D(p(y_w))=-D(p(x_w))$ with $D(p(x_w))\ne 0$. For a regular right
invariant measure with degree marginal $c$ times Lebesgue measure,
`SplitTranslationAction.lineTrace` proves `LineTrace` for this correlation.

The proof uses `SplitCoordinates.translate` to pull the three identities
back to the product. Both determinant shifts have degree zero and their
compact coordinates are inverses. Choose Haar probability on the compact
factor and apply `SplitCylinderAction.lineTrace`. By `integral_pull` on
the product of the first test and the conjugate second test, scaling the
result by $c$ gives the required normalization.

`lineTrace_diagonalCorrelation` applies this to the determinant norm-one
diagonal modulo rational points, assuming the displayed translation
identities, the two degree conditions and a compatible quotient measure.
The coordinates come from `nonempty_diagonalSplitCoordinates` and the
marginal from `integral_diagonalQuotientDegree`.
