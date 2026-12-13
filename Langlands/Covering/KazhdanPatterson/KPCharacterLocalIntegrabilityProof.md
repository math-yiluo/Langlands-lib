# Local integrability of Kazhdan–Patterson characters

`Langlands.KazhdanPatterson.kpCharacterLocalIntegrability` proves
`KPCharacterLocalIntegrabilityStatement`. For every irreducible admissible
representation in that statement, a single locally integrable function
represents the character distribution for every Haar measure. Its values
above regular semisimple matrices give `HasCharacterValue`. On this locus
the product of its norm and `kpWeylDiscriminantFactor` is bounded in a
neighborhood of each point of the cover. The representation may have any
action of the covering kernel allowed by the statement.

This is the Kazhdan–Patterson case of W.-W. Li, *La formule des traces pour
les revêtements de groupes réductifs connexes. II. Analyse harmonique locale*,
Ann. Sci. Éc. Norm. Supér. (4) 45 (2012), Théorème 4.3.2 and Corollaire 4.3.3,
pp. 820–821.

## Proof

Apply `kpCharacterLocalIntegrability_of_subgroupFourierBounds` from
`KPCoverCharacterReduction`. In this reduction semisimple descent on the
cover gives local character densities. Conjugation and gluing give one
representative for all Haar measures, with the regular values assigned
using local constancy. The bound near semisimple lifts uses exponential
coordinates and comparison of the group and Lie algebra discriminants.
Conjugation then transfers the estimate to a neighborhood of each point.
The invariant distributions encountered in descent are invariant under
the kernel of a commutator character on centralizer units. This is an open
finite index subgroup containing the commutator subgroup.

For every such subgroup of the units of any finite dimensional semisimple
algebra, `subgroupInvariantFourierBound` gives the required Fourier density
and its compact weighted bound. Its proof uses dimension induction on regular
subgroup orbitals, combining parabolic descent, elliptic slice descent and
the compact annulus estimate. The test identity is already in the required
form. Expanding `WeightedBoundedOnCompacts` and `adjointEtaWeight`, then
applying `absE_toReal_eq_residueNormalizedAbsoluteValue`, expresses the
bound with the residue-normalized absolute value used in the reduction.
