# From the DVR and generic bounds to openness

`Langlands.AbelianScheme.chevalleyRankOpennessReduction` proves
`ChevalleyRankOpennessReductionStatement`. The proof uses only existence and
uniqueness from the well-definedness hypothesis in its direct arguments
about ranks. It also passes the full hypothesis to the generic bound.

## Pullback of rank loci

Transport along an isomorphism of smooth groups over an algebraically closed
field keeps the same neutral component and abelian quotient and composes
the inclusion with the isomorphism. The inclusion still represents the
neutral component by `RelativeIdentityComponent.comp_open`.

A single geometric point with known ranks tests membership in a rank locus.
All geometric points over the same point have the same singleton image,
so uniqueness of the two ranks makes the test independent of the choice.
For a base change `b` and a group isomorphic to the pullback, take the
geometric point given by an algebraic closure of the residue field on the
new base. Existence supplies ranks there. Transporting along the base change
comparison gives those ranks over the composite geometric point on the old
base. The two tests agree, proving `pullback_locus` for every predicate on
ranks.

## Finite type affine bases

On a locally Noetherian scheme a strict specialization is realized by the
two points of a trait by `nonempty_dvrSpecialization`. Pullback compatibility
and the DVR bound therefore give stability under generalization.

For `Spec A` with `A` of finite type over `ℤ`, use
`Langlands.Algebra.isOpen_of_stableUnderGeneralization_of_forall_exists`.
For a prime `p` in the locus, pull the group back to `Spec (A ⧸ p)`. The
generic point maps to `p`. The generic bound gives an open neighbourhood
there contained in the preimage of the locus. The quotient map of rings is
surjective, so this neighbourhood is induced by an ambient open set. Choose
a basic open in that set containing `p`. Every prime in this basic open
containing `p` belongs to the locus, because it lifts to the quotient
spectrum. This is precisely the additional condition in Nagata's criterion.

## Arbitrary bases

On an arbitrary affine base, `smoothConnectedSubalgebraDescent` gives a
model over a finitely generated subring, with smoothness and connected
geometric fibres. The open locus on the model pulls back to the desired
locus under the comparison isomorphism. Finally choose an affine open
neighbourhood of each point of the locus. Its preimage of the locus is
open by the affine case, and its image under the open immersion is the
required open neighbourhood in the original scheme.
