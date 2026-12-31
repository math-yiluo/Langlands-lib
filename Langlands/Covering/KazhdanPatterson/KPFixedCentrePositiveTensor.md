# Positive adelic tensor normalizations

`kpTraceReferenceMass` is the real integral of the restricted product of
a family of real functions pulled back along a global map $p$. In
`exists_positive_projectedReference` take proper local maps $a_i$ from
locally compact groups to the coordinate spaces. Assume that the levels
are compact open cofinitely, that $p$ is proper, and that $p(1)_i=a_i(1)$.
The global measure is finite on compact sets and positive on nonempty open
sets, with the topological and Borel assumptions in the lemma. Then there
are local Haar measures and a `kpTraceProjectedReference` with strictly
positive real mass.

This is a refinement of the construction in `KPTraceCentreNormalization`.
Choose nonnegative compactly supported continuous functions positive at
the indicated coordinates, using level indicators cofinitely. Normalize
the local Haar measures by their pullbacks so that the integrals are one.
The construction `mk_reference` of `KPTracePairedReference` gives the
projected reference and nonvanishing of its integral. The product is
nonnegative pointwise, so its real integral is positive.

`KPTraceCoverData.exists_positivePlaceTensor` applies this result twice
to the split centre measures of a number field in rank $r+1$. On the
linear side the maps come from inclusion of the centres and the adelic
coordinate equivalence. On the covering side they are projections
restricted to centres. Properness follows from closedness of the centres,
the coordinate homeomorphism and properness of the finite covering maps.
The linear reference tensor theorem at exponent one and the covering
reference tensor theorem of `KPTraceReferenceTensor` give both normalized
averages. Combining them as in `exists_placeTensor` gives `PlaceCharacters`
and `RealizesTensor` for every compatible pair with the indicated trivial
split restriction, with the local measures and the two strictly positive
real normalizations fixed in advance. These normalizations may differ.
