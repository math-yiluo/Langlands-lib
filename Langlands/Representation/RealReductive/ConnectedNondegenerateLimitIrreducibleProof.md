# Irreducibility of nondegenerate limits on a connected group

`connectedNondegenerateLimitIrreducible` proves simplicity of the
Harish-Chandra module of a given limit of discrete series with nondegenerate
data. The limit realization need not be unitary. See Knapp, *Representation
Theory of Semisimple Groups* (1986), Theorem 12.26(a),(b), printed pp. 460–462,
especially the multiplicity argument on p. 462 and the translation construction
of §X.9, p. 378.

The proof supplies the two inputs to
`isIrreducible_limit_of_regularSeed_primaryRoundTrips`.

* For a regular discrete-series parameter, identify the measurable structure
  with the Borel structure. The fundamental series, the unitary coinvariant
  bound and Jacquet weight translation give integral Blattner models. The
  compact Cartan cover and descent, strict square integrability criterion,
  trace formula, Weyl orbit comparison and elliptic orthogonality identify
  a model equivalent to the given representation. The bottom weight theorem
  then gives the specified infinitesimal character and lowest compact type.
* For translation by a finite-dimensional representation, the lowest weight
  vector and the regular shift give uniform Cartan data for translation out
  and back. The compact Cartan makes the zero group full and the split Lie
  component trivial. Thus the trace comparison gives the primary composition
  factor condition on Hilbert models. The discrete series is unitary on the
  whole group. Its irreducibility and the identification of the Hilbert and
  algebraic finite duals transfer the condition to the translated module.

The reduction applies the multiplicity-one argument to the specified
translation and transports simplicity to the given limit.
