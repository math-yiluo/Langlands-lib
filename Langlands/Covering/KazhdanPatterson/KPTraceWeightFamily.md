# Simultaneous archimedean factors on the covering side

`KPTraceCoverData.TraceLift` is the covering fibre relation from `KPWordTraceComparisonStatement`. A submodule of the automorphic Hilbert space belongs to the fibre of a spherical cuspidal class if it belongs to the specified family of summands, is genuine and irreducible, and satisfies the local lift condition outside the displayed finite set.

`exists_traceWeightFamily` chooses one irreducible unitary representation at infinity and its integrated operators for each submodule. On every lift fibre, the trace of this operator family gives the archimedean factor in `TraceWeightFactor` simultaneously for all tests, labels and selected finite Haar measures. The hypotheses include rank greater than one, Mezo's first assumption, tameness and chosen uniformizers outside the displayed places, and orthogonality and irreducibility of the given family.

For each submodule lying in some fibre, `outsideLine_cuspidal` gives the outside conditions needed for `exists_traceWeightFactor`. The resulting weight formula refers only to the submodule, so the same choice works in every fibre containing it. For the other submodules there is no weight constraint. The proof uses the trivial unitary representation on the complex line there, and applies choice to the resulting pointwise existences.
