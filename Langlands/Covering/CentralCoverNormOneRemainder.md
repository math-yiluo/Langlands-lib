# Rapid remainder on norm-one representatives

`IsRapidRemainderSet` describes a fundamental set of norm-one representatives
paired with optional simple roots. The pairs cover every norm-one point
up to left translation by a lifted rational element. On the pairs the
chamber remainder of each smooth rationally invariant function of uniform
polynomial derivative growth decays faster than every inverse height power.
The constants may depend on the function and on the power.

`exists_rapidRemainderSet` uses the finite right Siegel cover of a connected
reductive group. It takes all lifts of the norm-one representatives and
uses their compact prefix, positive torus and compact suffix decompositions.
Each decomposition permits a maximizing root or the zero option. A finite
cover bounds the finite projections, and the restricted simple roots span
the rational character space of the positive torus used here. Thus
`chamberRemainder_decay` applies without any complementary coordinates.
The set of pairs is common to all functions and all levels. No measurable
selection of a decomposition is required.
