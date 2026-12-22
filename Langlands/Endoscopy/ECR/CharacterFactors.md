# Matching composition factors by specializing characters

This is a derived criterion for the comparison of induced representations in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §6.4,
Lemma 6.4.3(1), pp. 111–113. It applies to smooth representations of a
locally compact totally disconnected Hausdorff group with a fixed Haar measure.

`OccurrenceTest.equivalentTo T` accepts the isomorphism class of `T`. For an
irreducible `T`, `Counter.on_factors` evaluates its counter on the distribution
character of an admissible representation with a given composition series.
The value is the cardinality of the fiber over the class of `T` in the map
sending each graded piece to its irreducible class. Consequently equal
characters give equal finite fiber sizes. `match_series` chooses bijections
on all fibers and joins them using `Equiv.sigmaFiberEquiv`. The resulting
bijection of indices pairs isomorphic graded pieces, including all repetitions.
`factors_of_distribution` obtains the two series from finite length and uses
the bijection to identify their lengths and prove `HaveSameJordanHolderFactors`.

`CharacterLimit` means convergence at each Schwartz–Bruhat test separately.
`factors_of_frequent_equivalence` requires admissibility throughout both
families and at both limits, and finite length at the two limits. If the
families are isomorphic frequently along the filter, their character values
on each test frequently agree. Uniqueness of the complex limit then gives
equality of the limiting distributions. The argument requires neither
convergence of intertwining operators nor invertibility at the special
parameter. The application to a particular induction family still requires
its testwise convergence and the frequent equivalences.
