# Weyl orders in Levi coordinates

`LeviCoordinates.weyl_dvd` derives an order comparison from
`LeviCoordinates.weyl_image`. The weight action embeds the Weyl group of
the split pinning in its image. In the supplied coordinates this image is
the image of `leviWeyl D S` under conjugation by the character lattice
identification. The order of the image divides the order of this subgroup,
which divides the order of `leviWeyl D Set.univ`. The last group is itself
the weight image of the abstract Weyl group of $D$.

Consequently, if $K$ has characteristic $p$ and $p$ does not divide the
order of the Weyl group of $D$, the actual order maps to a nonzero scalar
of $K$, hence to a unit (`weyl_isUnit`). This applies to the ambient group
by taking the full root set and to the Levi by taking its root subset.
