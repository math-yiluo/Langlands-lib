# Reduction of the Cartan Fourier coefficient formula to elliptic character theorems

`HasUnitaryEllipticOccurrenceOnLevis` formulates elliptic occurrence with the given
Hilbert norm unitary on the norm-one group of each connected full Levi. It requires a
nonzero coefficient for each genuine cover character without a negative imaginary
stabilizer, for any elliptic Cartan, positive system and Haar measure on that group.

`cartanFourierCoefficient_of_ellipticCharacterData` supplies the character data for the
general Cartan Fourier coefficient reduction using the two elliptic character theorems
on the attached full Levi. The Cartan subalgebra is elliptic in that Levi. After choosing
a Haar measure there, `exists_zeroLeviCharacterData_of_unitaryFullLeviOccurrence` carries
the occurrence and expansion witnesses to the zero Levi. The Fourier coefficient then
follows from the induced character pairing and the tempered summand decomposition.
