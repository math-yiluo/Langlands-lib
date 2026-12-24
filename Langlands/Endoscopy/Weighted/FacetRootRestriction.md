# Integral coordinates on a split subgroup

`LeviCoordinates.ofRootImage` takes split pinnings of $G$ and $H$ over a
field $K$, a morphism $j:H\to G$ with monomorphic underlying map, and an
isomorphism $e:T_G\to T_H$ of the pinned tori whose composite with the
inclusion of $T_H$ and $j$ equals the inclusion of $T_G$. The ambient
pinning has `LeviCoordinates` for the root set $R$ of a based datum $D$.
Choose a nonzero vector on each ambient root line. Suppose that $S\subseteq R$
consists of precisely the indices for which this vector lies in the image
of the differential of $j$. The result gives `LeviCoordinates` for the
pinning of $H$ with the same lattice and root set $S$. The new character
map sends an ambient character to its composite with $e^{-1}$.

The point of using the differential only for the support condition is to
keep the coroot pairing integral, even over fields of positive characteristic.
The construction applies to split charts whenever the inclusion has been
expressed in the two pinned frames.

## Proof

First transport the subgroup root datum to $T_G$ along $e^{-1}$ using
`IsRootDatumOf.torusTransport`. For an ambient root, the differential
preserves and reflects membership in its weight space by
`lieKernelHomLinear_mem_weightSpace_iff`. If the subgroup weight space is
nonzero, its nonzero vector maps to a nonzero vector on the ambient line.
By `splitRootLieLine` every vector on that line is a scalar multiple of
this image. Conversely a nonzero ambient root vector in the differential
image has a nonzero preimage of the given weight. This gives
`root_iff_mem_range`.

Every subgroup root is ambient by `roots_subset_comp`. The line criterion
therefore identifies the range of the transported root map with the
image of $S$ under the ambient root map in the specified coordinates.
Both maps are injective, giving the required equivalence of indices.

For equal roots on the common torus,
`IsRootDatumOf.coroot_eq_of_comp_of_finite_weylImage` identifies their
coroots. Its finiteness hypothesis follows from `splitTorusWeylImageFinite`
for the ambient split maximal torus. The ambient pairing formula and
`torusTransportRootDatum_pairing` now give the subgroup pairing formula
on every character.
