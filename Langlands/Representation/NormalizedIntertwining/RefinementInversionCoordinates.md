# Coordinates of the inversion radical under refinement

`inversionPositionEquiv` labels the entries of the inversion radical by matrix
positions. An entry above the target block diagonal belongs to the domain of
integration exactly when its column precedes its row after the inverse Weyl
permutation. Positions inside one target block retain their order under that
permutation. Consequently the inverted matrix positions are precisely the
entries in the inverted target block pairs.

The coarse and refined Weyl permutations coincide on matrix positions.
`refinedInversionCoordinatesEquiv` identifies their coordinates using these
positions. The entry formula `inversionRadical_apply` then proves
`refined_inversionRadical` by comparing the coordinates entry by entry.
`measurePreserving_refinedInversionCoordinates` reindexes the finite product
of copies of the coordinate measure along the same bijection.

These identities concern the standard integral for the permutation of whole
intervals in Mœglin–Waldspurger's refinement. [Original paper, §I.1 and p. 639](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
