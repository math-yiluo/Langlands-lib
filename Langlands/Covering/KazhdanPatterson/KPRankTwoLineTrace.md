# Combining continuous and discrete contributions in rank two

`RankTwoMoments.LineTrace` describes a continuous contribution as a function
of the mixed word. A single family of unitary lines and integrable complex
densities works for all words. The integrals of the absolute densities are
summable, and `HasSum` specifies the sum of the weighted integrals for each
word. The definition abstracts the continuous part of `LineMoments`.

`UnitaryLine.of_twists` puts opposite twists of independent unit complex
numbers $a,b$ into the required form. The common unit is the exponential of
$i(\arg a+\arg b)/2$ and the shift is $(\arg a-\arg b)/2$. The frequency
may be any nonzero real number. This calculation is pointwise at a place.
It imposes no common determinant on different lines.

`LineTrace.sub` takes the disjoint union of two line families, negating the
second density. Its absolute integrals are unchanged by this sign and the
weighted integrals combine by `HasSum.sum`.

For `LineMoments.of_traces`, write $T,U$ for the genuine and ordinary
discrete contributions to a word and $t,u$ for their continuous terms.
Suppose $T+t=U+u$. The genuine sum over $I$ equals $T$ and the ordinary
auxiliary sum over $J$ equals $U-w(y)b$, where $w(y)b$ is the distinguished
term. On $I\sqcup J$ negate the auxiliary coefficients. Subtracting the
distinguished term from the resulting sum gives $T-U=u-t$, represented by
the preceding difference of line families.

`KPRankTwoSelbergMoments.of_traces` applies this calculation to all matching
tests with fixed discrete systems and separated local character factors. The
maximum of the two trace bounds works at each place. The source conditions
on $I$ and the cuspidal block exclusions on $J$ pass through unchanged.
The trace identity, line expansions and the nonzero distinguished factor are
hypotheses of this assembly result.
