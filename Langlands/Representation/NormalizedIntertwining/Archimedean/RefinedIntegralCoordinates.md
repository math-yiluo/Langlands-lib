# Coordinates of the archimedean intertwining integral under refinement

The comparison of the intertwining integrals in Mœglin–Waldspurger (1989),
§I.10, printed p. 639, uses the same permutation of matrix positions and
the same inversion radical for both the coarse block permutation and its
refinement.

`refined_weylRepresentative` applies the Tits lift to the equality of
coordinate permutations from `RefinementWeyl`. For `refined_inversionRadical`,
the entry formula from `TransferCombinatorics` expresses the radical matrix
in terms of its inversion roots. The map `refinedInversionCoordinatesEquiv`
keeps the matrix positions, so the two matrices have the same diagonal,
inversion entries, and zero entries.

`refinedInversionCoordinatesMeasurableEquiv` sends a coarse coordinate vector
to the fine vector obtained by reading its entries at the same matrix
positions. `measurePreserving_refinedInversionCoordinates` applies the
product-measure reindexing theorem to this equivalence. The last two lemmas
use it to compare integrability and integrals of functions evaluated on the radical.
Together with equality of the Weyl representatives, they apply to the
standard intertwining integrand for any fixed function on the ambient group.
