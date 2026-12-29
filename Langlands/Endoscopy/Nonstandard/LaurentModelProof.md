# Constructing the full Levi family in a given frame

`laurentModel` proves `LaurentModelStatement`. It uses the ambient part of
the local model construction and keeps track of the geometric isomorphism
and the map on characters.

## The pinned twist

`ambient` factors the given action through the group preserving the base.
It uses `EtaleRightTorsor.inductionStatement` to change the structure group
of the given torsor to that group. `exists_twistData` then twists the split
group, the torus and its inclusion over the ring of integers using the
coefficient field $k$. Restricting the charts along the map of torsors
recovers a twist for the input action. `restrict_chart` proves that the
associated isomorphism at the original frame agrees with the one at its
image. On a test scheme this follows from naturality of the frame map.

In `ambient_of_twist` the image of the frame transforms by the based
action, by equivariance of the map of torsors. The special fibre admits a
frame over the separable closure of the residue field, so `frame_special`
gives maximality there. On the geometric generic fibre the proof follows
`Weighted.LocalModelFrame`. For both the group and its torus, compose the
tower isomorphism for extension from $k$, the frame isomorphism, and the
tower isomorphism for passage through the generic fibre. These three
squares commute with the inclusions. `field_chart` therefore gives the
split maximal torus, root datum and the weight formula in `PinnedFrame`.
Rewriting the weights as the characters of the split torus transported
through the frame allows `frameChar_transport` to compute their Galois
action. The generic identification of this model is the identity, so the
group isomorphism agrees with `pinnedGenericIso` by `restrict_chart`.

## The given diagram

Each row contains the full root system. Its index equivalence and lattice
map thus identify the whole datum, and its Levi subset is full as well.
`row` obtains an invariant regular direction from the original base and
descends it to a cocharacter of the generic torus. This gives quasi-splitness
and a Galois pinning. Reindexing the characters and roots along the given
row preserves the roots, pairings and equivariance by the three diagram
identities. `primitivePinning` normalizes the pinning in the model lattice
while keeping the torus and the character map. The same pinning serves
both sides of the identity Levi inclusion. The integral torus supplies the
parabolic charts, and the primitive vectors give integrality on both sides
because the differential of the identity is the identity.

Finally, the Weyl order of each row divides the original Weyl order.
`localModelInputs` supplies the family construction for each row with its
specified Euclidean frame. Choosing these integral families together gives
the required unramified family. At the full row, composing the new character
map with the inverse diagram map recovers the original framed characters.
