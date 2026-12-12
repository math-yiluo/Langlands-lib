# The anti-genuine projection of Schwartz–Bruhat functions

`Distribution.antiGenuineProjection` averages the left translates of a test by
a finite coefficient group with the weights \(\varepsilon(a)\). Each
translation is a homeomorphism, so the resulting operator preserves
Schwartz–Bruhat space. The finite character average has inverse character
covariance and fixes tests already satisfying that covariance. If the
coefficient group is central, the operator commutes with conjugation.

The span of anti-genuine conjugation differences can therefore be tested
against ordinary invariant distributions. A distribution invariant on the
anti-genuine tests extends to such a distribution by composition with the
projection, and the extension agrees on anti-genuine tests. The equivalence
then follows from `Distribution.mem_conjugationDifferenceSpan_iff`.

This realizes the anti-specific component of the coinvariant space in Wen-Wei
Li, *La formule des traces pour les revêtements de groupes réductifs connexes.
II. Analyse harmonique locale*, §4.2, p. 820. The source ID is
`li-2012-trace-formula-coverings-II` and the PDF SHA-256 is
`418999db4c10b5ef96cc03845418e334f9818555e7e64a852d7b9d23da745a61`.
