# Subtraction in the metaplectic character identity

`HasKPCharacterLiftIdentity` retains admissibility and the local character
formula of `IsKPCharacterLift`, including the same star map, normalization
and sum over the power fibre. This internal definition allows a reducible
principal series as a middle term. `HasKPCharacterLiftIdentity.lift`
recovers the original relation given irreducibility on both sides and the
specified coefficient action on the cover.

`IsShortExactInEitherOrder A B C` means that $B$ is the middle term of a
short exact sequence whose ends are $A$ and $C$ in either order. For
admissible smooth complex representations of a locally compact Hausdorff
totally disconnected group, `hasCharacterValue_sub_of_exact` recovers the
character value of $C$ from values for $B$ and $A$ at the same element.
For each Haar measure, `Character.distribution_eq_add_of_isShortExact`
expresses the distribution of $B$ as the sum of those of the ends. Testing
on functions supported in the intersection of the two neighbourhoods of
local constancy yields the difference of the two known values.

`HasKPCharacterLiftIdentity.sub` applies this argument to two such sequences
with carriers in `Type`, one on the cover and one on the ordinary group.
Suppose the middle terms satisfy the lifting identity and a pair of ends
also satisfies it. If the remaining terms are admissible, they satisfy the
identity too. The argument subtracts character values at the star element
on the cover and at each root on the ordinary side. The degree is nonzero,
so `InducedLift.power_fibre` gives a finite fibre over a regular semisimple
power. Reindexing by this finite set permits termwise subtraction with the
same discriminants and coefficient weights.
