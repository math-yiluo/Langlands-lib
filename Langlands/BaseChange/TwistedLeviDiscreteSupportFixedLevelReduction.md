# Fixed-level discrete-support finiteness from blockwise extraction

`twistedLeviDiscreteSupportFixedLevel` proves
`TwistedLeviDiscreteSupportFixedLevelStatement` for a characteristic-zero
cyclic extension with its supplied module topology. For any Haar measure and
compact open subgroup of a standard Levi product, it covers the irreducible
σ-stable admissible representations of discrete support with nonzero fixed
vectors by finitely many invariant unramified twist orbits. The representatives
in the cover are σ-stable and have nonzero fixed vectors at the same level.
The base field, extension field and complex representation carrier universes are
independent.

The proof presents the extension field as a finite extension of `ℚ_p` on
the same field and with the same topology. A discrete-support representation
either shares a cuspidal induction with a discrete representation or is
itself discrete. In the latter case `relativeCuspidalEmbedding` supplies
the common induction. The inclusion of standard parabolics implies inclusion
of the block cuts by testing permutation matrices. This identifies the
inducing Levi as a flattened block refinement. At positive rank, the
discrete constituent factors into irreducible admissible σ-stable block
representations. The proof applies
`exists_block_sigmaDiscreteSeries_twist_of_not_mem_leviProperInducedSpan`
to this factorization and the twisted character outside the proper-induced
span. For each factor it gives an exact-support witness in the classification
universe with an invariant unramified twist that is σ-discrete. These
witnesses allow the application of `relativeDiscreteSupportFixedLevel`.
The union of the resulting covers over all refinements is finite.

In rank zero the Levi is a subsingleton group. A nonzero vector gives an
equivalence from the scalar line to any irreducible complex representation.
The proof uses one visible σ-stable representative if one exists, with the
trivial twist connecting it to all others.

This implements the fixed-level covering step associated with Rogawski
(1988), §10, Proposition 10.1 and its proof, printed pp. 224–228.
