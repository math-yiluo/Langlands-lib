# Weak cyclic base change compatible with Henniart's candidate

`candidateCompatibleWeakBaseChangeReduction` proves
`CandidateCompatibleWeakBaseChangeReductionStatement`. Assuming candidate
existence, each cyclic prime-degree step admits one weak cyclic base-change
map satisfying (CI1) in every rank where the candidate is defined. The field,
Weil representation and automorphic representation universes are independent.

For a cyclic prime-degree step `S`, the proof takes the map `Ch` from
`BaseChange.certifiedLocalCyclicBaseChange`, along with its weak base-change laws and
certification for every nonidentity automorphism. The Galois group has prime order,
so the proof can choose a nonidentity element. Certification at that element and
the Library theorem `BaseChange.sigmaLiftUniqueness` (uniqueness of σ-lifts,
Henniart–Lemaire 2011, II.2.9, Remarque (2)) give unramified-twist equivariance of
`Ch` by `certifiedCyclicBaseChangeTwistEquivariance`.

`candidateFiniteImageBaseChangeCompatibilityReduction` applies to `Ch` using
candidate existence, the weak laws and certification at every nonidentity
element. It establishes (CI1) for finite-image Weil classes.
`candidateBaseChangeTwistReduction`
then uses candidate existence and equivariance to extend the finite-image identity
to every irreducible Weil class. The conclusion uses the same `Ch` for the weak laws
and compatibility (CI1).
