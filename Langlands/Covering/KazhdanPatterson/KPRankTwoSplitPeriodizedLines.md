# Periodized mixed words on the diagonal

Write $P$ for `splitPeriodization` on the determinant norm-one diagonal
$Z$, with rational subgroup $\Lambda$. For a family $k$ of compactly
supported continuous tests indexed by lists of Hecke letters,
`splitWordPeriod` assigns to a mixed word $l$ the value
$$
 \operatorname{tameScale}(q,l)\,(P k_{\operatorname{tameLetters}(l)})(\Lambda 1).
$$

`lineTrace_splitWordPeriod` gives a sufficient condition for these values
to have a `LineTrace`. Suppose a family $f$ on $Z$ has the three
`SplitTranslationAction` identities under right multiplication and the
two translating elements at each place have opposite nonzero degrees.
For a fixed test $g$ and a locally finite measure $\mu$ with compatible
quotient measure $\nu$ for counting measure, assume that at every rational
diagonal element $a$ one has
$$
 k_j(a)=\int_Z f_j(az)\overline{g(z)}\,d\mu(z),
 \qquad j=\operatorname{tameLetters}(l).
$$
The topology and measure hypotheses include local compactness, second
countability and Borel measurable spaces as in the diagonal integral.

`SplitTranslationAction.periodize` sums each pointwise identity over the
rational diagonal elements. The finite support theorem for each translate
justifies addition of the two sums in the trace identity. By
`period_splitGroupCorrelation`, the period at the identity of the
correlation equals the quotient pairing of $P f_j$ with $Pg$. This uses
`rationalDiagonalEquiv` to identify the ordered pairs of nonzero rational
entries with $\Lambda$. Substituting the assumed rational values and
applying `lineTrace_diagonalCorrelation` gives the result.
