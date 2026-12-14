# The level Levi and the open-cell weight

For an antidominant character $a$, `targetShape` refines the ambient blocks
by the level sets of its coordinate parameters as in `SimilitudeLevelLevi`.
`HasLevelImages` isolates a consequence of restriction to this Levi. It asks
for an irreducible spherical image given a detecting Jacquet weight for the
source, confinement of every matching target label to that Levi, and an
intertwiner nonzero on the spherical vector. This is the form of the image
criterion of `PrincipalSeriesImageCriterion` needed in a matrix chart.

For a chamber pair $(d,a)$ take a representative $x$ of block reversal.
If the Jacquet weight of $a$ at $y$ equals that of $d$ at $x$, cancellation
of the half modulus gives $ya=xd$. Evaluating coordinate parameters at the
image under $y$ of each position shows that $y$ preserves the parameters of
$a$, since those of $d$ are reversed. The original blocks are preserved too.
Thus the monomial representative lies in `targetShape`'s Levi.

`MatrixChart.sphericalSubrepresentationStatement` assumes `HasLevelImages`
and the indicated matrix, Iwasawa and spherical integral hypotheses. The
block reversal weight detects quotients by `PrincipalSeriesMatrixDetection`.
The convergent representative from `PrincipalSeriesChamberPairs` gives a
standard operator nonzero on the spherical line by the c-function formula
and `c_ne_zero_inCone`. Applying `HasLevelImages` gives the required image
for every such pair. The two existence results for chamber pairs then give
both weak chamber conclusions via `sphericalSubrepresentationStatement_of_images`.
