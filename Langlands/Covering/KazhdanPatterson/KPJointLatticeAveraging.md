# Normalizing functions on products of lattices

The internal predicate `UnitLatticeAveraging` records a mass-one domain, measurable translations and the unfolding equality for every nonnegative measurable function. Both `IsFundamentalDomain` and `IsAddFundamentalDomain` give this property for countable groups with invariant measures and measurable translations, when the domain has mass one. The proof interchanges the nonnegative sum and the integral over the domain.

`UnitLatticeAveraging.integral_one` evaluates an iterated integral on two such spaces if the sum over pairs of translates is one everywhere. It unfolds the outer integral and then each inner integral. Interchanging the outer sum with the inner domain integral recovers the product sum. Both remaining integrals of one are one. The inner measure is assumed s-finite for measurability of the integrated function.

`UnitLatticeAveraging.normalizer` applies the result to a normalizing function pulled back through a measurable map. An equivalence between translation pairs and subgroup elements intertwines the translations with left multiplication, so the required sum is precisely the normalizing condition for counting measure. This permits the two coordinates to describe multiplicative or additive lattices as appropriate to the split and Jordan centralizers.

Finally `exists_lattice_weight` uses the continuous normalizing function for a discrete subgroup and the density formula for a compatible quotient measure. It expresses the measure of each measurable subset of the quotient as the integral of this one weight over its preimage.
