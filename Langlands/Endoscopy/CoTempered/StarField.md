# Common field coordinates for the scalar induction

`StarFieldStatement` is an auxiliary implication for the use of a single
Weil group throughout the calculation in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Corollary 6.5.2
and §§7.1–7.2 (pp. 118–125).

The place consists of the ground field, extension, optional choice of
quadratic lift and identification of the ground Weil group. Its labels
are the irreducible Weil classes of the extension. Fix representatives
of all the catalog entries in this common field, with changes of basis
at each group index. Assume the Weil maps agree with the identification
on the ground group. Each representative is given as an irreducible
first factor tensored with the prescribed Arthur factor. A sign for
each classical group detects the blocks of its type by the existence
of an invariant form of that sign.

Assume complete reducibility of local parameters and the tensor tests
of `StarTensorStatement`. The common representatives then satisfy
`GroundCompatible`. At any marked presentation over this place, assume
both keys are presented, the ambient key is co-tempered, the inducing
parameter has no bad part, and the two groups have the same type test.
Then `StarWeilCoordinates` holds with the fixed set of labels. This
includes the length comparisons even if the marked GL factor was given
in different coordinates.
