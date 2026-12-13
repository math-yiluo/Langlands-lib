# Square-integrable targets with the prescribed central character

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §28, pp. 104–105,
use the local correspondence of §26, pp. 95–96, at the distinguished
places. The local input here is [`KPMetaplecticCorrespondenceStatement`](KPMetaplecticCorrespondenceStatement.md),
with the character identity in the conventions of Zou, *Local metaplectic
correspondence and applications* (2023), §3.1, (3.2) and Proposition 3.6.

## Local assertion

`HasUniqueKPFixedCentreEllipticLift` requires, for every choice of local
splitting data, a genuine irreducible smooth lift whose character on the
whole centre is the given character. It must be square-integrable modulo
the centre for every Haar measure on the central quotient. The predicate
also records essential square integrability and requires uniqueness up to
isomorphism among essentially square-integrable genuine irreducible smooth
lifts with this central character, for the same splitting data.

`KPMetaplecticCorrespondenceStatement.unique_ellipticLift` proves this
assertion conditional on the local correspondence. It takes the forward
implication with the two compatibility equations and uses unitarity of
the covered central character to remove the twist by
[`kp_squareIntegrable_of_unitary_center`](KPTemperedNormalization.md).

## Specialization at a finite place

`IsKPCompatibleCentralCharacter.exists_ellipticLift` applies this result to
an irreducible essentially square-integrable component of a cuspidal
realization. Admissibility and Schur's lemma give a scalar character.
[`scalar_eq_place`](KPFixedCentreMatching.md) identifies it with the local
restriction of the ordinary idele class character. On the cover, use the
restriction of the prescribed adelic character to the full local centre.
It is unitary by composition. The two equations for the coefficient subgroup
and the scalar powers follow from [`finite_coefficient` and `finite_power`](KPFixedCentreLocalTrace.md).
The pairing at this completion is the inverse arithmetic pairing, and
`WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect` transports the
hypothesis on the global family of kernel characters.

`IsKPCompatibleCentralCharacter.three_ellipticLifts` applies the result at
each of the three indices of §28, retaining the ordinary witnesses and the
supercuspidality condition at index zero. Distinctness of the places is
unnecessary for this step. Both specializations still assume the local
correspondence. Constructing pseudo-coefficients and proving the global
trace identity are separate problems.
