# Simultaneous stability under compact intertwiners

`compactIntertwinerSpan` is the range of `KFiniteDual.evalSum` on the space of
intertwiners from the coordinate representation of a finite-dimensional
subrepresentation. The argument of `exists_finiteDimensional_stable_of_admissible`
in `AdmissibleStableFinite` gives a simultaneous stability result. Each vector
lies in such a span by taking its orbit subrepresentation and the inclusion in
coordinates. For an admissible representation with continuous finite orbits,
the span is finite dimensional. The group preserves it by the intertwining law,
and every commuting endomorphism preserves it by postcomposition.
`exists_coverCompactFinite_block` specializes this to compact-finite smooth
vectors of an admissible irreducible unitary representation of a finite central
cover, using Haar measures with probability normalization on the lifted compact.

`coverCompactFiniteLieAction_graph` gives a differential consequence. Suppose
$T$ commutes with the compact action and $U$ is a finite-dimensional subspace
stable under that action. The image of $U$ under $u\mapsto (ju,jTu)$, with $j$
the Hilbert inclusion, is closed and contains every simultaneous compact
translate of each such pair. Differentiating a lifted compact one-parameter
subgroup by taking limits of difference quotients shows that the derivative
pair lies in that image. Injectivity of $j$ gives stability of $U$ under the
compact Lie action and commutation of that action with $T$ on $U$.
