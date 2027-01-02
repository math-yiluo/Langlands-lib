# Spherical words in the unweighted Abel transform

Let $F$ be a number field. Assign to each element of an index set $W$ a
finite place of $F$. `SplitSphericalWord` records a family of compact tests on
the determinant norm-one group indexed by lists of letters in
$W\times\{0,1,2\}\times\{\mathrm{false},\mathrm{true}\}$. Each test is
left invariant by the normalized image of the standard local compact at
every assigned place. Prepending a letter acts by the corresponding
spherical convolution via `splitPlaceShifts`.

For each test take the unweighted Abel transform with additive Haar measure
on the adeles and Haar measure on the standard compact, and multiply by
$\exp d$ where $d$ is the diagonal degree. `SplitSphericalWord.action`
proves the three relations of `SplitTranslationAction` for these functions.
The unweighted integrands at the translated diagonals are integrable by
compact support, and the constant weight is invariant. Thus the single-letter
formulas give the trace coefficients $q,1$ and the determinant translations.
`splitNormalize_action` converts such formulas into the two unit coefficients
for the trace divided by $\sqrt q$, keeping both determinant translations.

`splitWordPeriod_normalize` removes this multiplication by $\exp d$ from the
period at the identity because it fixes every rational value. For compatible
measures on the diagonal group and its quotient by the rational diagonal
with counting measure, `lineTrace_splitNormalize` applies the correlation
span criterion of `KPRankTwoSplitTranslationTest`. The degrees are nonzero
and opposite by `KPRankTwoSplitPlaceNormalization`. In particular,
`SplitSphericalWord.lineTrace` gives `LineTrace` for the scaled Abel periods
provided the normalized empty-word Abel test belongs to the span of compact
test correlations on the diagonal group. This last membership is a hypothesis.
