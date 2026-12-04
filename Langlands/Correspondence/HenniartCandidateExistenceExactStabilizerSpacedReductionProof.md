# Henniart's candidate from spaced induction

`Langlands.Henniart.candidateExistenceExactStabilizerSpacedTCReductionWithLocalClassFormation`
proves `CandidateExistenceExactStabilizerSpacedTCReductionWithLocalClassFormationStatement`.
The local relative class formation gives an arithmetically normalized
family of local invariants. `globalFundamentalClassStatement` then supplies
an arithmetic fundamental-class family `c`.

For the given p-adic field `K` and homomorphism `q` from its absolute
Galois group to a finite group,
`henniartGlobalizationExactStabilizerSpacedTC_of_inputs` supplies a
number-field extension `E/F`, a totally complex base `F`, a place `v`
and an identification of its completion with `K`. The proof supplies
`harrisDatumCharacterRealizationExactStabilizerSpaced`,
`commonClosureReciprocityExistence`, `localInducedRestriction`,
`associatedCentralCharacter` and `localTransferReciprocity` to that
globalization. Every unitary class supported on `q` is then covered in
the exact Grothendieck group by a class in the Weil image at `v`.

The proof uses `compactSpace_adeleQuotient` and the standard finite
additive character at `v`. The certified pole comparisons and
`relativePolePairing` give a positive isometry `T` on the generated
lattices. The resulting `henniartCompositeMap` has the required
properties by the composite-map hypothesis over `F`.
`continuousRestrict_completionWeilTransport_eq_iff` turns exact coverage
into membership in the domain of this map.

`Langlands.Henniart.candidateExistenceExactStabilizerSpacedReduction`
proves `CandidateExistenceExactStabilizerSpacedReductionStatement` by the
same argument with `henniartGlobalizationExactStabilizerSpacedReduction`
and general associated supercuspidal induction. The proof applies the
general pole-comparison and composite-map premises over the resulting base
as in `Langlands.Henniart.candidateExistenceExactStabilizerReduction`.

This construction follows Henniart (2000), Théorème 3.1, Lemme 2.8
and §§3.7–3.8, using the spaced form of Harris (1998), Proposition 4.8
in the globalization.
