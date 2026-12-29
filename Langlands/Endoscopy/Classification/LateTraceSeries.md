# Coefficients in a pointwise convergent trace series

`LateTraceSeriesStatement` gives a convergence criterion for the separation step in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.12)–(7.4.14), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §8.4, (8.4.7)–(8.4.8). This is a derived argument for passing from an unordered trace series to finite character expansions. A finite expansion of the total distribution need not a priori control the labels in an infinite sum just by linear independence.

`RestrictionLabel` is the range of the trace map restricted to identity-supported tests. The assertion applies to these trace functions at one place and to products over a finite family of places with a positive real scale depending on the tuple of labels. In both cases Haar measures are regular and right invariant, and each subgroup has index one or two. The tests for positivity are `IsIdentitySquare` at each place. The complex order means that a nonnegative number is real and nonnegative.

For either family $T_l$ the conclusion `TraceSeries` includes linear independence and nonnegativity of the coefficients of any finite combination nonnegative on squares. It also gives two assertions for pointwise unordered sums.

* If the summands $a_i T_{p(i)}$ are individually nonnegative on squares and sum to a finite expansion with coefficients $d$, then $0\le a_i\le d_{p(i)}$ for every $i$. Hence only labels in the support of $d$ can carry nonzero weights.
* If every nonzero summand has label in a given finite set and the pointwise sum exists, then the sum has a finite expansion supported in that set. For each label its coefficient is the unordered sum of the weights with that label. Here arbitrary complex weights are allowed.

The first assertion can be applied to positive tests to confine the support before applying the second to general tests. The conclusions concern the number of distinct restrictions and allow infinitely many summands with a common restriction. No spectral factorization or convergence for a specific automorphic series is assumed to follow from this criterion.
