# Comparison inputs for the operator on segment quotients

`SegmentQuotientComparisonFor` uses the segment data of
`SegmentQuotientIntertwiningAtPointFor`. The permutation `τ` acts on the
quotient blocks and `σ` moves all the factors of each segment in their order.
The map `wlam` assigns to each factor its moving segment exponent after
the reversal.

The first input compares the unnormalized integrals. The source embedding
realizes the image of the segment-reversal operator, and the target
embedding describes the corresponding inclusion for the reordered segments.
Both act by fixed maps on the compact charts. For the self-dual Haar measure,
a full presentation of the fine integral induces a coarse presentation with
the pulled-back denominator and commuting numerators. This formulates the
induction-in-stages comparison used in §I.10 through presentations, with
the segment images of §I.8 identifying the induced submodules.

`SegmentQuotientScalarComparison` compares the two products of normalizing
factors for any Langlands parameters of the coarse and fine blocks. The entire
numerator products agree after restriction, and the denominator products agree up to a
nowhere zero entire factor. Each inversion of `τ` contributes the
Rankin–Selberg factors of two quotient blocks. Their Langlands parameters
are the sums of the appropriately twisted parameters of the segment factors.
The product over the resulting pairs is the contribution of the inversions
of `σ` lying over the original inversion. The entire nonvanishing multiplier
allows the ratio of epsilon products in this comparison.

`SegmentQuotientComparisonStatement` gives both inputs for the real and
complex parameter systems. Adding `DiscreteSeriesSegmentRealizationStatement`
allows the canonical source embedding to be compared with the given embedding
at a parameter where the reversal operator has a value.
`SegmentQuotientIntertwiningAtPointReductionStatement` states the resulting
conditional implication for the normalized operators.

These are presentation-level formulations of the ingredients in C. Mœglin
and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22
(1989), §I.8, pp. 633–634, §I.10, p. 639, and the multiplicativity
formula in §I.2 (5), p. 609.
