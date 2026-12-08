# Central support at a fixed finite level

`HasNormOneSummandCharacter` says that the real norm-one part of the centre
acts on a canonical automorphic summand through a prescribed character.
For a centrally covariant real test of character \(\chi\), the product
operator is zero on a summand without the character \(\chi^{-1}\) on this
subgroup. The proof writes the product operator as a scalar multiple of
the compression of an adelic integrated action. If the compression is
nonzero, covariance of the adelic test forces the inverse character on
the summand.

`AutomorphicTensorFactors.exists_levelRealRepresentation` assumes a
division datum satisfying the Harris rank alternative, a compact canonical
quotient and an irreducible canonical summand. Its joint realization uses
a compact subgroup whose pullback at infinity is the prescribed Harris
compact group. The theorem also assumes a continuous \(\chi\), the inverse
character on the real norm-one centre of the summand, and a bi-invariant
finite Haar measure of volume one at the chosen compact open level.
At a nonzero vector in the twisted fixed space, it constructs a Hilbert
column and a real representation in universe zero. The finite-level
projection makes the column pointwise fixed by the level. The norm-one
character and the exponent of the positive-scalar character give the
full central character \(\chi^{-1}\). The theorem records a nonzero
fixed vector in the canonical summand and identifies the compact and
Lie actions on the archimedean factor after the corresponding scalar twists.

`exists_common_dualInfinitesimalCharacterScalars` takes one real
representation with the dual coefficient character and extracts its
scalar action of the centre of the universal enveloping algebra. When
the coefficient dual is nonzero, its scalar action determines each
scalar uniquely. The same scalars therefore describe every real
representation with that dual infinitesimal character.

These are the spectral restrictions used before the fixed-level
finiteness and Hecke isolation in Kottwitz (1992), proof of Lemma 4.2,
pp. 660–661. The argument here implements the restrictions through the
canonical Hilbert decomposition and the closed real column.
