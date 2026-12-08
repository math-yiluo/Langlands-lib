# Degeneracy of a Lie coset meeting a deeper lattice

`DegenerateCosetOfDeeperIntersectionOnBuildingStatement` expresses the first
assertion of Proposition 13.7.4 of Kaletha and Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), printed p. 483, PDF p. 514, for supplied Lie
filtration data on the reduced building. The November 2024 corrections
leave this assertion as printed.

The parahoric data have `ValuationBuildingData.HasCommonApartments`, so
any two reduced building points lie in a common translate of the canonical
apartment. The Lie filtration data satisfy `IsAdjointCompatible`, which
gives the descended lattices `lieFiltrationOnBuilding`. Periodicity gives
`lieFiltrationPlusOnBuilding_le`, so the strict lattice at depth `r` is a
submodule of the lattice at depth `r`.

For arbitrary reduced building points `x, y` and real depths `r < s`, take
`X` in the lattice at `(x, r)`. A point of the intersection of its coset
with the lattice at `(y, s)` is an element `Y` of that deeper lattice such
that `Y - X` belongs to the strict lattice at `(x, r)`. The conclusion
`IsDegenerateLieCoset` gives a representative of the same coset contracted
to zero by a cocharacter over the ground field, in the sense of
`IsCocharacterNilpotent`.

The mathematical reduction to `DegenerateCosetOfDeeperIntersectionStatement`
uses the inverse of the common apartment translate to carry the three
lattices back by the adjoint action. Conjugating the cocharacter carries
nilpotence back to the original coset.
