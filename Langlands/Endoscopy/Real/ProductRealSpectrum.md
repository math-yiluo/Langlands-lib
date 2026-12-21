# Recognizing all signed placements from the standard class

`Cartan.SignedSpectrum x e` asks that the absolute values of the integer
coordinates of $e$ be distinct and that the set of their nonzero values be
exactly the nonzero part of `planeSpectrum x`. The latter is read off from
the orthogonal planes of the real standard class. This criterion uses the
index set of the frame and no choice of row presentation.

For any discrete presentation and increasing chamber $C$,
`Chamber.signedSpectrum_iff` identifies this condition with membership in
the signed permutation orbit of the ordered weight vector. The forward
construction first compares the ranges of $|e|$ and the chamber weights
away from zero by `Chamber.mem_range`. One range is then contained in the
other, depending on whether $|e|$ takes the value zero. Injectivity and
equal finite cardinalities give equality and in particular locate the
possible extra zero of type D. The two equivalences with the common range
give the permutation, and testing negativity gives the signs. Conversely,
taking absolute values of `Chamber.exponent` recovers the chamber weights
up to permutation.

`Frame.weightForm` and `Frame.weightLift` use these integer coordinates
as coefficients and character exponents respectively. The lift uses the
fixed positive system, so the base character includes the inverse of the
coordinate product for the half sum of positive roots. Reindexing the
product and using `Frame.parameter_move` give `Frame.exists_position`,
which recovers the same signed placement for both constructions.

`Frame.SpectralFamily` requires a discrete occurrence at such a lift.
`Frame.spectralFamily_iff` permits the use of any fixed discrete presentation
and arbitrary positions and signs for its planes. In particular it includes
the increasing placements of `Frame.Family`. `SpectralFamily.action`
uses `DiscreteOccurrence.action` and `Frame.central` to compute the action
on every vector for central tests with common coordinate $a$ satisfying
$a^2=1$. Changing the universe of the scalar tests is allowed by verifying
standard image membership directly with `standardImage_realSum`. This
calculation applies even if different signs or permutations give distinct
real Weyl orbits. The definition does not separate the two type D parity
classes or assert that all these representations form a single packet.
