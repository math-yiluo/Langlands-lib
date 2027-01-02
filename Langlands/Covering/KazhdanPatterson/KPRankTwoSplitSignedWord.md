# The unweighted Abel period of signed word pairs

Fix a number field, signed transfer data and a finite set $V$ with all
places outside $V$ tame. For a signed word pair $Q$ at the empty word,
`SignedWordPair.sphericalTest` extends its ordinary test to arbitrary
lists of spherical letters outside $V$. The finite data, Schwartz property
and tail units of $Q$ give continuity and compact support of the initial
full test by `kpJointFiniteUnits.full`. The definition `kpJointFiniteLinear`
provides the required unit factors off $V$, so `splitJointTest_word`
gives `sphericalTest_word`. For every word $l$ of trace and determinant
exponents, `sphericalTest_eq` identifies the function at `tameLetters l`
with the ordinary test of any signed pair for $l$ with the same initial data.
Both functions agree with the split-averaged joint test.

Let $P$ assign such a pair to each exponent word. Use additive Haar measure
on the adeles and Haar measure on the standard compact in the Abel integral.
Take a locally finite measure on the diagonal and a quotient measure
compatible with counting measure on the rational diagonal. Assume that the
degree-normalized Abel transform of the ordinary test of $P([])$ belongs to
the span of correlations for this diagonal measure. Then
`lineTrace_abelPeriod_of_span` proves `LineTrace` for the function
$$
 l\longmapsto \operatorname{jointMomentScale}(V,l)\,
 \operatorname{abelPeriod}(P(l)).
$$
This follows by applying `SplitSphericalWord.lineTrace` to the extension
from $P([])$ and using `sphericalTest_eq` at every word. The equality
`ordinaryWordScale_eq` identifies the two residue-cardinality conventions.
