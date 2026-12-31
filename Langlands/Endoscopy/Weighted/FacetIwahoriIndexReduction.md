# Transporting the full alcove fixer and computing the lifted index

`Chart.Lifts.map_alcoveFixer` uses the action of the lift at every
position. By composition and inversion of `Chart.Carries`, conjugating
the group element corresponds to moving its fixed position. The
equivalence of the same-alcove conditions in `FacetHeckeWalls` and
surjectivity on positions give the assertion for the intersection of
all the point fixers.

`iwahoriIndex_of_alcoveIndex` is a reduction of `IwahoriIndexStatement`
to `AlcoveIndexStatement` and `WallProductStatement`. Regularity passes
to the image position by `Chart.Lifts.regular_iff`. After conjugation
of the alcove fixer the first hypothesis replaces the group index by
the Lie lattice index. `Iwahori.lattice_wall_product` with the second
hypothesis computes this last index as the defining product of `Transport.param`.
