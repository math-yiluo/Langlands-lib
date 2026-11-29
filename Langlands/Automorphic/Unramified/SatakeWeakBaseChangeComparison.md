# Arithmetic weak base change from Satake characters

`Langlands.BaseChange.IsUnramifiedBaseChangeHom.comp_satake_eq_iff`
identifies matching Satake characters with the power relation on their
parameters. Given the base change homomorphism of degree `d` and a lower
parameter `s`, the proved Satake character theorem supplies a character
at `s.power d` on the upper spherical Hecke algebra. By the definition
of the base change homomorphism, this character is the lower character
composed with the homomorphism. If it equals the supplied upper
character, their values on the standard double cosets coincide. Those
values determine the parameters by `eq_of_standardHeckeScalar_eq`.
The converse follows from the same base change property.

`Langlands.Automorphic.Unramified.satakeWeakBaseChangeComparison` proves
`SatakeWeakBaseChangeComparisonStatement`. The proposition on Satake
characters compares two spectral systems of the same positive rank at
almost every finite base place, using all places of the upper field
above it. Each upper completion is packaged over the residue prime of
the lower completion using the equality of rational contractions.
The theorem applies the local comparison with the actual residue
degree at each upper place. In the reverse direction the unramified
base change homomorphism and both Satake characters exist by the
proved local statements. The exceptional sets and the absence of
ramification are preserved.

This is the arithmetic form of the relation between unramified
parameters in Arthur–Clozel (1989), Chapter 1, §6.3, equations (6.1)–(6.2),
printed pp. 54–55. The local homomorphism acts by substitution of powers
under Satake, as in Henniart–Lemaire (2011), I.1.3, printed p. 6.
