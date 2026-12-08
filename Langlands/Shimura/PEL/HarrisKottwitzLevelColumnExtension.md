# Extending the real column by its scalar character

`NormOneRealRepresentation.extendFiniteEquiv` identifies the compact-finite
vectors before and after extension by a positive split-centre character.
The map is the identity on the underlying vectors. It transports the
compact action with its scalar twist and the Lie action with the
differential of that twist.

`AutomorphicTensorFactors.exists_columnRealRepresentation` applies this
extension to the closed automorphic column. The resulting representation
is unitary on the norm-one group and its action there agrees with the
canonical Hilbert action. A prescribed character on the norm-one part
of the centre gives the same character on the full real centre after
extension. The equivalence on compact-finite vectors identifies the
original tensor factor's Lie action plus the scale differential. In
matrix coordinates that differential is the logarithmic exponent of the
character times half the infinitesimal multiplier.

These are the real factors with prescribed positive scalar action
in the spectral argument in Kottwitz (1992), proof of Lemma 4.2.
