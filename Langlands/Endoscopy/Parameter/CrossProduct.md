# Splitting the pairwise gamma product

In AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Corollary 4.5.3 on p. 97, a choice of negative summands separates an Arthur parameter into two parts. This module gives the product calculation behind the use of Proposition 4.5.2 there. The inputs are a finite family of GL Arthur classes over the quadratic Weil subgroup and a bijection from two finite index sets, taken in disjoint union, to the original index set. The left side designates positive summands and the right side negative summands. Either may be empty.

`prod_Ioi_split` first permutes the indices so that every positive index precedes every negative one. It writes the strict upper triangle using a filter, splits both products over the two consecutive intervals, and simplifies the inequalities. The off-diagonal rectangle with negative first index contributes only ones. This uses symmetry and commutative multiplication, so no cancellation at zeros or poles is required. The additive version follows by using the multiplicative notation for an additive monoid.

`classProduct_split` and `classSum_split` apply these two identities to modified gamma quotients and differences of orders, using symmetry on representatives. The remaining rectangle is `crossProduct`, with order differences summed in `crossSum`. For common parity, `crossProduct_order` applies `pairRatio_order` to each entry and takes two finite products of analytic extensions. The continued value at zero is $(-1)^{\mathrm{crossSum}}$.

Here the quotient is expanded over pairs of summands. Identifying this product with a single quotient for the two direct sums, and identifying a ratio of packet pairings with a ratio of comparison scalars, are separate steps.
