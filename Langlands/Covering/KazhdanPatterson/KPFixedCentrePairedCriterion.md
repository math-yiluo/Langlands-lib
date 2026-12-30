# A criterion for the fixed-centre lift using paired sums

`HasPairedControl` asks for one complete pairwise orthogonal family of
irreducible subrepresentations in the discrete spectrum satisfying two
conditions. `HasLiftIsolation` says that in this family a full lift
excludes every other weak lift with the prescribed centre and elliptic
components at $a,b$. The second condition excludes
`HasPairedCancellation` for $b,w$ in that family.

`uniqueFiniteLift_iff_pairedControl` proves that this criterion is
equivalent to `HasUniqueFiniteLift` under the following hypotheses.
The rank is at least two. The source is trivial on the split centre,
with the given central character and compatible covered central character.
The completion identifications are bicontinuous and respect the base
field. The invariant quotient measure is finite and nonzero. The three
places are distinct and have essentially square-integrable source
components, with a supercuspidal component at $a$. The proof assumes
finite character lifts for this source and centre, matched source powers,
and `HasSwitchingTransfer`. It imposes no separate finiteness bound on
opposite types. This equivalence does not establish paired control or
discharge the local and comparison assumptions.

The forward implication chooses a complete orthogonal decomposition and
applies `HasUniqueFiniteLift.isolation` and
`HasUniqueFiniteLift.no_pairedCancellation`. In the other direction,
`lift_or_pairedCancellation` supplies the alternative. Its proof enlarges
the three places by all failures of the ordinary good conditions and
uses the splittings of the assumed character lifts there.
`detPowerTransfer_change_split` transports the needed transfer to these
splittings since `isHomeomorph_twisted` identifies both local topologies
with the same adelic topology. Equivalence of irreducible component
models preserves supercuspidality and essential square integrability.
Now `commonEllipticComparisons` gives the common indexed family, so
absence of a full member forces the two trace identities by
`HasCommonEllipticComparisons.pairedCancellation`. Excluding this case
leaves a full member. `HasLiftIsolation.uniqueFiniteLift` extends
uniqueness to arbitrary competing discrete subspaces.
