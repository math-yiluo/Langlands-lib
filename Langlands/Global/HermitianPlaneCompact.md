# Compact open subgroups for plane congruences

This is a topological consequence of the displacement conditions in
`HermitianPlaneCongruence`. Work over the finite adeles of the rationals.
The diagonal entries are units in the coefficient algebra. The order is
compact, the scaled order is compact and open, and the additive subgroup
specifying the block is open.

`planeWindowParam` multiplies each core coordinate on the left by its
specified coefficient and fixes the two plane coordinates. With the inverse
diagonal it takes the compact product of copies of the order onto the test
window. Joint continuity of displacement and the tube lemma now show that
requiring displacement into the open grid on the entire window is an open
condition. The block condition uses finitely many continuous evaluations.
Intersecting with the same conditions after inversion gives openness of the
subgroup.

For compactness, `exists_plane_lattice_multiple` uses the finite quotient
of a compact additive subgroup by its intersection with an open subgroup.
For any vector, the integral adelic multiples form a compact subgroup, so
some positive integer multiple of the vector lies in the grid. Since the
congruence subgroup preserves the grid, evaluation at this vector is
confined to a compact set obtained by rescaling the grid. Apply the bound
on a finite basis to both a group element and its inverse. The closed
embedding into pairs of endomorphisms and closedness of the open subgroup
then give `IsPlaneCongruenceLevel.isCompact_subgroup`. Each level orbit is
a compact continuous image.
