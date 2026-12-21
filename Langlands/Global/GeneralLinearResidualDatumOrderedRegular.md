# Ordered regular evaluations have Speh shape

`IsRegularDatumExponent L s` means that each pair $(L_i,s_i)$ occurs
at most once. Different labels may carry the same exponent. This is the
injectivity condition needed to use the bound in
`HasDatumPacketEvaluation.ordered_pole_count` as a count of distinct
endpoints.

## Consecutive pairs

`IsRegularDatumExponent.consecutive` uses only the lower bound of $b-1$
on the number of matched unit pairs. If two pairs share a target, their
sources have the target's label and its exponent plus one. Regularity
identifies the sources. Thus projection to the target is injective and
hits every index except zero, since each pair is increasing.

Consider a step from $i$ to $j=i+1$. Some $k<j$ is paired with $j$.
If $k<i$, strong induction at $k$ pairs it with $k+1$. Both targets
then have the label of $k$ and its exponent minus one, so regularity
gives $k+1=j$, a contradiction. Hence $k=i$.

## Application to residual data

For a packet evaluation with nonincreasing real parts, the lower bound
holds with the source labels. The zero sum of the exponents fixes the
additive constant in the resulting progression by `eq_interval_of_unit_gaps`.
Thus `interval_of_ordered_regular` gives the centred interval in the given
order. For $b>1$, `speh_of_ordered_regular` applies `speh_of_interval` to
obtain the full class multiset, and `speh_of_strictAnti` specializes this
to strictly decreasing real parts.

`residualSpehDatum_of_ascent_or_repetition` applies the reduction
`residualSpehDatum_of_higherMatchingSupport`. It suffices to handle packets
in that reduction with either an ascent in the real parts or a repeated
labelled exponent. The ordering here refers to the detecting packet.
