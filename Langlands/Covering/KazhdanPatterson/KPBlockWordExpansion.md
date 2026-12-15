# Induction on the ranks of the correction terms

`KPBlockWordExpansion R V r F` asks for a single expansion of a trace on all words, with convergent sums and bounds on the support for each standard scalar. Each supported parameter is either already a proper cuspidal product or an almost everywhere Euler product of at least two positive rank systems in the family $R$. That family is indexed by rank minus one and finite exceptional set.

`KPBlockTraceInduction R` specifies the input for an internal induction argument. Each system in $R$ must either have isobaric data or occur in a bounded trace expansion with a coefficient of positive real part. All coefficients in its fibre must have nonnegative real part. The difference between a scalar multiple of a linear restricted cuspidal trace and this trace must have a block expansion for the same family $R$. The tests, trace labels and scalar can vary with the system being detected.

`KPBlockTraceInduction.isobaric` proves by strong induction that every member has isobaric data. In the trace case `KPBlockWordExpansion.of_lower` handles the correction terms. Every factor has strictly smaller rank by `KPLowerBlockProduct.rank_lt`, and `KPLowerBlockProduct.proper` combines the data obtained by induction. Thus the discrepancy has a proper expansion. `kpIsobaricWordExpansion_of_proper` gives an isobaric expansion of the trace, and `kpDetectIsobaricParameter` uses the positive term to obtain the claim. In particular the argument never requires a smaller positive rank in the rank one case.

Finally `KPBlockWordExpansion.proper` applies the resulting isobaric data to any block expansion over $R$. The trace identities, bounds and positive tests are hypotheses of this argument.
