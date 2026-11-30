# The identity σ-lift in degree one

`Langlands.BaseChange.isSigmaLift_self_of_characterLocalIntegrability` gives the
local degree-one lift of an irreducible admissible representation of `GLₙ(F)` from
`CharacterLocalIntegrabilityStatement`. Here the extension is `F/F`, the cyclic
automorphism and intertwiner are identities, and the constant is one.

Local character values are invariant under conjugation. The proof uses
`HasCharacterValue.conjugate` and uniqueness to establish this invariance for the
locally integrable character at every regular semisimple element. In degree one
norm association is ordinary conjugacy. Thus the character takes the same value
on associated regular orbits. Weighting both concordant tests by this character
preserves concordance by `AreConcordant.mul_of_orbitValues`. Both weighted tests
are integrable by local integrability and compact support. Their integrals are the
respective traces, and `concordantIntegrableIntegralEquality` makes them equal.
This implements the degree-one case of the distributional identity of
Henniart–Lemaire (2011), II.2.7.
