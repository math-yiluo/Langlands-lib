# The two cells of a rank-one parabolic

`simple_cell_of_lift` treats a representative whose preimage on rational
points represents a simple relative reflection. Transport the relative Tits
system along the rational point equivalence. The standard parabolic for the
empty set is the supplied point Borel by the endpoint formula and the
presenting cocharacter.

The unipotent Weyl factorization from opposite cell geometry expresses each
radical element as \(yz\), where \(n^{-1}yn\) belongs to the opposite radical
and \(n^{-1}zn\) belongs to the original one. Write the right Borel factor in
\(b n^{-1} m u\) as a torus element times a radical element and apply this
factorization to \(u^{-1}\). The conjugates of \(m\) and \(z^{-1}\) can be
absorbed into the left Borel. This identifies the range of the intertwining
coordinates with the full Bruhat cell of the simple reflection.

Bruhat uniqueness separates this cell from the Borel. By `TitsRankOneIndex`
their union is the standard parabolic subgroup for the singleton. At a point
of the second cell the union agrees locally with that cell because the Borel
is closed. The cell is locally closed by `RationalBorelCellTopology`. A
subgroup locally closed at one of its points is closed, giving the assertion.
