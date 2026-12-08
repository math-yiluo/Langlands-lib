# The partition by regular slope chambers

Let \(F\) be a nonarchimedean local field with its valuation-induced topology.
`compactJacquetSlopeSaturation B` consists of \(\mathrm{GL}_n(F)\)-conjugates
of elements of `compactJacquetSlopeChamber B` whose block diagonal image is
regular semisimple. `CompactJacquetSlopePartitionStatement` asserts that these
saturations are open, pairwise disjoint, and cover the regular semisimple
locus of \(\mathrm{GL}_n(F)\).
The underlying Levi chamber is invariant under Levi conjugation by invariance
of the equal-slope cutoffs in the individual blocks.

The centralizer of a regular semisimple chamber representative is a maximal
torus contained in its block Levi. `WeylTorus.compactJacquetSlopePoints` is the
inverse image of the open Levi chamber under the continuous map taking
regular torus points to their block diagonal coordinates.
The ordinary Weyl conjugation map sends every open set to an open set,
because near each source point it is an open embedding. The image of the
product of the quotient by the torus and the open chamber in the torus is
an open neighborhood of any given ambient conjugate of the representative.
This proves openness of the saturation.

`compactJacquetSlopeConjugacy` implies disjointness by uniqueness of the
ordered block shape. The covering result is `compactJacquetSlopeCover`.
The equal valuations within each Levi block impose the compact condition
of Clozel's §2.1, p. 258. Together with strict contraction on the upper
radical, they give the \(P_m=P\) characterization of \(M_c^+\) on p. 259.
Its conjugation saturations give the partition on p. 261 of Laurent Clozel,
*The fundamental lemma for stable base change*, Duke Mathematical Journal
61 (1990).
