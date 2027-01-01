# Simultaneous normalization of an ordinary germ

This internal application of `GermChartHaarStatement`,
`MatrixGermPatchStatement` and `GermFiltrationStatement` concerns the
ordinary regular coefficients compared in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, Appendix D.4, p. 189.

Start with an ordinary character expansion with an `OrbitFiber` and a
right invariant Haar measure. Use an equivariant topological group and
linear change to a matrix group and Lie subspace as in
`MatrixGermPatchStatement`. In particular the chart there is a matrix
exponential, the action is conjugation, the pairing comes from applying
an $F$-linear map to the matrix trace of the product, and the tangent maps
are commutators. There is an injective linear frame for the Lie
centralizer at each regular representative, with one common parameter
space and additive Haar measure. Require preservation of the form and
agreement of the two charts near zero. The matrix group is locally
compact, second countable and totally disconnected, with continuous
action on the Lie subspace.

There are positive factors $c,l$ for the group and additive measures and
positive factors $a_r$ for the regular orbital distributions. The new
additive measure is self-dual, as is its pushforward to the matrix
space. With the indicated measure changes and the regular distributions
multiplied by $a_r$, the regular coefficients become
$$(c/l)\,D_{j,r}/a_r,$$
where $D_{j,r}$ denotes an original regular coefficient. Lower
coefficients are multiplied by $c/l$ and lower distributions are unchanged.
The resulting germ has the same orbit fiber. Each new regular term in
matrix coordinates has weight one and the required frame mass on a
matching compact open lattice. That mass is the nonzero quotient of its
self-dual volume by the volume of its preimage under the centralizer frame.

For each index with nilpotent image and commutator rank equal to the
regular dimension, take compatible Whittaker subgroups and characters and
a `PolarFiltration` in the matrix coordinates. The result gives
`WhittakerLattices` in the original coordinates with these new measures.
If every occurrence has Whittaker multiplicity at most one, the new
regular coefficient is the indicator of the existence of a nonzero
Whittaker functional. The normalization is common to all such choices.
