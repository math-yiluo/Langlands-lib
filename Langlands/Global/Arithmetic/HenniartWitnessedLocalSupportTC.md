# Attached local support of totally complex witnessed generators

`Langlands.VirtualRepresentation.RelativeGlobal.exists_witnessedGenerator_localSupportTC`
uses the local presentation, central-character comparison, and totally complex
form of Théorème 2.4 of Henniart (2000). It returns a witnessed generator for
an irreducible unitary relative Weil representation weakly associated with a
cuspidal class. The Weil element realizes the exact restriction to the local
Weil group. Over a supplied identification with the completion, the attached
component of that cuspidal class has a supercuspidal support whose lattice
encoding is the transported automorphic element of the same generator.

The proof chooses an irreducible and admissible local presentation of the
cuspidal class and uses weak association to give its central character modulus
one. Théorème 2.4 supplies an equivalence with normalized induction of
unitarizable supercuspidal factors. `WitnessedGenerator.ofUnitaryInduction`
uses those factors for the lattice element and expands the exact Weil
restriction. `localUnitaryExpansion_spec` gives the equation with the exact
class along the supplied local-to-relative Weil map.
`IsobaricData.exists_localSupport_of_normalizedInduction` uses the same
factors for the attached support, transporting the field and supercuspidal
carrier universe along the specified identifications.
[Witnessed generator](HenniartWitnessedGenerator.md)
[Totally complex associated induction](../../Automorphic/AssociatedFactorTCStatement.md)
