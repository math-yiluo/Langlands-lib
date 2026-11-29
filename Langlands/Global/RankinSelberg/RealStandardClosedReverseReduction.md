# Closed standard images from reverse intertwiners

Assume each Langlands-ordered real standard module has a closed smooth
reverse intertwiner as in [the closed reverse statement](RealStandardClosedReverse.md).
`RealStandardClosedReverseReductionStatement` gives a closed standard-block
image presenting every irreducible admissible real general linear
\((\mathfrak g,K)\)-module.

Choose an algebraic quotient map from a Langlands-ordered module. The
reverse-intertwiner kernel theorem identifies the kernel of the nonzero
reverse map with the largest proper stable submodule, which is also the
kernel of the quotient map. Consequently the reverse map factors as the
quotient followed by an injective \((\mathfrak g,K)\)-map into the reversed
standard module. The smooth extension and its closed range are those of
the original reverse map.

The algebraic step implements the realization of the Langlands quotient
that Casselman uses in Theorem 10.4 of *Canonical extensions of
Harish-Chandra modules to representations of \(G\)* (1989). The proof uses
the Library's real quotient theorem and its reverse-intertwiner kernel
theorem in the block reversal convention.

The same proof applies at one rank in `realStandardClosedImageAt_of_closedReverseAt`.

The fixed-list version `realStandardClosedImageFor_of_closedReverseFor` uses an already chosen nonzero Langlands quotient map and the closed reverse map of that list.
