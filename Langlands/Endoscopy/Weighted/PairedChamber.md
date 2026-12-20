# Transporting a chamber across a paired inclusion

This construction derives a common chamber for the integral comparison
in C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 17.1 and Lemma 17.18.

For Levi pairs `M` and `H`, `PairedChamber M H` gives a chamber on each
side of `H` with the corresponding side of `M` as a face. In the second
rational cocharacter space it specifies a form positive on both sets of
simple coroots and a form cutting out the two faces on these sets. The
first set is transported by the rational isogeny.

`PairedChamber.of_left` uses only a chamber for the first inclusion and
the inclusion of the second Levi sets. The proof identifies membership
in a Levi by membership of the coroot line in its set of lines. Indeed,
polarization on the flipped datum turns the defining Levi cut into a
linear form on cocharacters with the same zeros on coroots. A nonzero
rescaling preserves those zeros. The correspondence of lines then gives
each second coroot as a positive multiple of a transported first coroot,
using reflection to reverse the sign if needed.

The inverse isogeny transports the regular form and the face form to the
second rational space. Clearing denominators on a lattice basis and
multiplying by the denominator again gives a positive square as scale.
The positive multiples above preserve regularity and nonnegativity, and
equivariance of the isogeny transfers stability of the positive system.
The line correspondences for both `M` and `H` identify the zero set of
the transported face form within the second subsystem.
