# Localized pullback of a polarization

`DualWitness.isPrimeToPPolarization_pullbackP` pulls a prime-to-\(p\) polarization
back along a localized isogeny over a connected locally noetherian base with
prime-to-\(p\) torsion orders invertible. The dual of the isogeny is inverted by
the dual of its inverse. After clearing a prime-to-\(p\) denominator of the
isogeny and one of the polarization, the numerator of the pullback is the
actual dual pullback of an actual polarization along an actual isogeny.
Its localization is invertible, which gives its prime-to-\(p\) degree.

`DualWitness.isPolarization_of_homToHomP_eq_positive_smul` recognizes an
actual map whose localization is a positive rational multiple of a
localized polarization. It compares the map with the actual polarization
at a prime-to-\(p\) numerator. The resulting ratio is positive, so
positive multiplication of polarizations on geometric fibers gives the
claim. This applies to the actual map recovered by away lattice reflection
in the normalization of Lan, *Arithmetic Compactifications of PEL-Type
Shimura Varieties* (2008), Proposition 1.4.3.3.
