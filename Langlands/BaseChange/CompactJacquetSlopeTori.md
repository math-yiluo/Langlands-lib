# Torus representatives for an ordered slope chamber

Let \(F\) be a nonarchimedean local field with its valuation-induced topology.
For a block shape \(B\), `CompactJacquetSlopeTorus F B` consists of rational
maximal tori of \(\mathrm{GL}_n(F)\) contained in the block Levi whose regular
points meet `compactJacquetSlopeChamber B`. Its `orbitRange` is the image of
the Weyl conjugation map restricted to this chamber in the torus coordinate.

`compactJacquetSlopeTori` gives a set of representatives for Levi conjugacy
of these tori. For every such set, the orbit ranges are nonempty, open and
pairwise disjoint, and their union is `compactJacquetSlopeSaturation B`.
The set of representatives is countable.

The proof chooses one torus per class from the quotient by Levi conjugacy.
For coverage, the centralizer of a regular element of the chamber is a
rational maximal torus contained in the Levi. Conjugation by the Levi
transports its chamber points to the chosen representative. If two ranges
meet, `compactJacquetSlopeConjugacy` places the conjugating element between
the two chamber points in the Levi. It therefore carries their centralizer
tori to one another. The ordinary Weyl conjugation map is open, so the ranges
are open. Second countability of the ambient group bounds the number of these
disjoint nonempty open ranges.

This refines the partition by \(G\)-saturations of \(M_c^+\) in the proof of
Proposition 2.1 of Laurent Clozel, *The fundamental lemma for stable base
change*, Duke Mathematical Journal 61 (1990), §2.1, pp. 259 and 261, by
indexing one saturation by its Levi torus classes.
