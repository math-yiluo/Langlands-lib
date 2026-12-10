# Local comparisons for an adjacent segment exchange

Each segment is built from an irreducible admissible discrete-series
inducing block over the chosen field ℝ or ℂ. Group two adjacent segments
together and retain each other segment as an individual group. In each
group put the fine inducing exponents in decreasing order of their real
parts. Suppose the exchanged segments have unseparated endpoints and
assume the sufficient endpoint criterion for irreducibility of pairs of
segment quotients in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(1989), §I.7, printed pp. 624–632.

`DiscreteSeriesGroupedLocalStatement` compares regular normalized values from
the common decreasing fine source in each group with the consecutive reversals
of that group's original and reindexed lists. For each of the two orders the
ranges agree. The two values from the common source have equal kernels. In the
two-segment group the result is `discreteSeriesReindexedPair` with the two
adjacent labels. In each single-segment group the fine parameters already
decrease, both order maps are the identity, and the normalized cocycle with the
identity implies uniqueness of the regular value.

The groupwise comparison is derived for the reordering step in Lemma I.8(ii),
printed pp. 634–635.
