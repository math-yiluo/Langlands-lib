# Interval and binomial calculations for peeling linked segments

`KPCuspidalSegment.overlapLength` counts the common members of two actual
supports. On a common cuspidal line, for a pair in precedence order, the
overlap runs from the beginning of the second interval to the end of the
first. Its length is strictly smaller than both segment lengths.

An unused position between two intervals separates their weak supports.
When the earlier first member is separated from the later interval by such
a gap, the first weak class of the earlier tail is absent from the later
interval. Singleton socles at different coordinates have distinct scalar
power values, by the strict decrease of their norms at a scalar of absolute
value below one.

The binomial count of the overlap term is strictly smaller than the count
of the pair. Pascal's identity splits their difference into the two counts
obtained by removing the first member of either segment. The later peel
decreases the overlap by one if the overlap is positive. When the initial
coordinates are consecutive, the earlier peel has contribution zero.

The interval conventions follow Kaplan–Lapid–Zou, §7.1, and the two terms
correspond to the embeddings in Lapid–Mínguez, Appendix A, Lemma A.9.
