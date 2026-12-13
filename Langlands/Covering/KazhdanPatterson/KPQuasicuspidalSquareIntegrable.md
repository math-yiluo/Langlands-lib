# Essential square-integrability of genuine quasicuspidal representations

`essentiallySquareIntegrableModuloCenter_of_isKPQuasicuspidal` treats positive
rank and an arbitrary central cocycle with coefficients in the $n$th roots of
unity, with the local splitting data and $n$ nonzero in the local field. For an
irreducible admissible genuine smooth representation which is quasicuspidal, it
proves essential square-integrability modulo the center for every Haar measure on
the quotient. This gives the square-integrability hypothesis needed when applying
the Jacquet formula to a quasicuspidal lift in Zou, Proposition 3.16 (1).

The proof uses `admissibleSchur_centralCharacter` and openness of the kernel of
the central character. `exists_kpRealPowerCharacter_unitaryCentralCharacter`
then gives a real power of the lifted determinant norm making the central
character unitary. This twist preserves quasicuspidality. A two-block parabolic
is proper because a full block parabolic would have at most one block index.
Every maximal Jacquet module of the twist therefore vanishes by the comparison
with coinvariants. The constant polynomial one annihilates each vector in the
zero space and has no roots. This supplies the strict spectrum hypothesis of
`kpCasselmanSufficiency`. Applying that theorem to the twist proves the result.
