# Series of autocorrelations for the split period

For a second countable locally compact Hausdorff group with a locally finite
Borel measure $\mu$, `splitSeriesSpan` is the complex linear span in
$C_c(H,\mathbb C)$ of those functions $f$ admitting a pointwise unordered sum
$$
f(z)=\sum_i\int_H u_i(zt)\overline{u_i(t)}\,d\mu(t).
$$
The factors $u_i$ are continuous with supports in a common compact set $B$
for each such sum. The correlations therefore have supports in $BB^{-1}$.
This allows one to use expansions that arise from extra integration
variables in split orbital integrals.

For the ordinary diagonal group over a number field, take the rational
diagonal subgroup with counting measure and a compatible quotient measure.
Assume local compactness and second countability of the determinant norm-one
group and use Borel measurable structures on it and on the diagonal quotient.
Let the family $k$ of compactly supported continuous diagonal tests satisfy
`SplitTranslationAction` for right multiplication, with $q(w)>0$ and
translations $x(w),y(w)$ of opposite nonzero diagonal degrees at every
place. Then `lineTrace_splitWordPeriod_of_series` gives a `LineTrace` for
`splitWordPeriod` if the initial test $k([])$ belongs to `splitSeriesSpan`.

At each point of the quotient, only finitely many rational translates can
meet a given compact set by closedness and discreteness. Hence
`hasSum_splitPeriodization` passes the pointwise sum through periodization.
`SplitTranslationAction.hasSum_tame` extends this identity from the empty
word to all expanded mixed words by induction using the three translation
recurrences. For a single autocorrelation, the action can be moved to the
first factor. Unfolding periodization gives the quotient correlation with
its initial factor, which has a positive line trace by
`positiveLineTrace_diagonalCorrelation`. The sum is a positive line trace by
`positiveLineTrace_hasSum`, using the identity at every word including the
empty word. Linearity of translation and finite support in the rational sum
then give the claim for the full span. Uniqueness on expanded words
identifies the constructed translation family with the given family there.
