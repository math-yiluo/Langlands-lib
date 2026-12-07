# The adjacent slice on the compact picture

The standard two-block group is identified with a factor of the Levi in which
the adjacent blocks have been merged. Restriction to its maximal compact
subgroup is the compact-picture version of the slice obtained from induction
in stages.

`adjacentPairEmbedding_mem_maximalCompact` uses the entrywise criterion for the
integral general linear group. The chosen Levi factor reindexes the entries of
the two-block matrix and its inverse. Each other factor is the identity.

`adjacentPairHalfModulus_eq_one_of_mem_maximalCompact` uses that the determinant
norm is one on each compact integral block. The resulting Levi point has
modulus one, so its half-modulus is one as well.

`adjacentPairCompactMap` precomposes a compact chart with the pair embedding
and right multiplication by a fixed compact element, then applies a linear
coefficient map. `compactRestriction_adjacentPairSlice` follows from evaluation
of the slice on the embedded pair. Its half-modulus multiplier is one there.

`adjacentPairCompactValue` uses the parameter-independent coefficient map
from the pure tensor calculation. `compactRestriction_adjacentPairSlice_fixed`
uses that value map on the source compact chart. On the target compact chart,
`adjacentPairCompactOutputMap` first pulls back the ambient coefficients to
source order and then reindexes the contracted coefficients in the pair.
`compactRestriction_adjacentPairIntegral` applies the integral comparison
pointwise on the pair compact group.
