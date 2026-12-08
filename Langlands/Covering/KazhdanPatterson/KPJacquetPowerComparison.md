# The Jacquet comparison on determinant-power tuples

Let \(B\) be a nonempty coarse block shape and \(S\) a refinement over a
nonarchimedean local field \(F\), with \(n\) nonzero in \(F\). Use central
cocycles \(K_s\) valued in the \(n\)-th roots of unity and form the covers
from their determinant twists by \(H\) and \(c\), where \(H\) is a pairing
of field units. Assume a comparison map for \(B\) and local splitting data
for the block and ambient covers. Let \(\pi_i\) be genuine smooth block
representations and let \(\tau\) be a genuine smooth representation of the
covered coarse Levi, all for the same faithful coefficient character.

`jacquetPowerEquiv` takes an intertwining equivalence on the group of
determinant-power block tuples. Its source is the \(k\)-fold power of
the pullback of \(\tau\) by `coarseLeviPowerMap`. Its target is the
\(l\)-fold power of the restriction of the external product of the
\(\pi_i\). It induces an intertwining equivalence on the determinant-power
tuples in the product of the refined block Levis. The source there is the
\(k\)-fold power of the pullback of the normalized relative Jacquet module
of \(\tau\) by `fineLeviPowerMap`. The target is the \(l\)-fold power
of the restricted external product of the normalized block Jacquet modules.

This comparison gives the passage to Jacquet modules in a length argument
for Kaplan, Lapid and Zou, Proposition 5.1, in *Classification of
irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field* (2023). The construction follows from
`range_blockCoverPowerProjection_refinedRadical`,
`refinedCoveredJacquetCharacter_fineBlockCoverLift` and the existing
relative and block normalized coinvariant comparisons.

The proof identifies the coinvariants of a finite product with the product of
the coinvariants. The forward map uses the projections. The inverse sums the
maps induced by the coordinate inclusions. Restrict the given equivalence to
the product of the split block radicals. Its source acts through the entire
covered relative radical, so the two definitions of its radical coinvariants
agree. On a tuple of representatives, the descended map applies the given
equivalence and takes the classes on the target side. The product modulus
identity shows that the map intertwines the normalized actions. The final
equivalence uses `refinedCoveredJacquetCoinvariantEquiv`,
`productJacquetActionEquiv` and `kpNormalizedJacquetCoinvariantEquiv`.
