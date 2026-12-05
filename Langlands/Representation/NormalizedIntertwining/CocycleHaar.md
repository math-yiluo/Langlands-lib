# Product measure in signed inversion coordinates

The composition of standard intertwining integrals uses a product
decomposition of the integration domains. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques*, §IV.1 (12), gives the composition
for parabolics with a common Levi. Here the domains are written as the
matrix coordinates of `inversionRadical` from
`NormalizedIntertwining.Basic`. The product in these coordinates uses
the signed representatives from `CocycleWeyl`.

The coordinate bijection sends an entry in an inverted block to its pair
of ambient matrix indices. The order comparisons for `coordinatePerm`
show that these pairs are precisely the ambient inversion roots. Under
this bijection, `inversionRadical` becomes the inverse of the coordinate
homeomorphism from `Group.GL.InversionUnipotentHaar`. This identifies
the quotient-point map as a composition of continuous maps.

For length-additive permutations, `exists_inversionProduct` first
reindexes both factors by the coordinate bijection. It then multiplies
each coordinate of the first factor by the product of its row and column
signs. Each multiplication preserves the measure because it is either
the identity or negation. The ambient inversion product preserves the
resulting product measure by `inversionProduct_measurePreserving`.
Reindexing the output gives the asserted measure-preserving map.
The entry formula for diagonal conjugation identifies its matrix product
as \((w_\tau n_1 w_\tau^{-1})n_2\).
