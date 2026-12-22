# Centralizers of initial segments of coroots

For a family $F$ of length $n$, `prefixCentralizer j` consists of elements of
$G$ whose adjoint action fixes the coroots at positions $i<j$.
`HasConnectedCentralizers` asks for connectedness of these sets with their
subspace topologies for $0\le j<n$. With $n>0$ the empty segment gives
connectedness of $G$. No condition is imposed on the simultaneous
centralizer of all $n$ coroots.

This criterion is derived from the Levi projection in the Langlands
decomposition. Let the split part of $Q$ be the line spanned by the first
coroot. For $n\ge 2$, the centralizer at $j=1$ is the Levi of $Q$, since
fixing a vector is equivalent to fixing its span pointwise. The continuous
map `zeroLeviPart` on this Levi is onto the zero Levi, being the identity
there. Thus `connectedSpace_zeroLevi` gives connectedness of the zero Levi.
If it realizes its full real points, `IsConnectedRealPoints.identityComponent`
then preserves this property on passing to its identity component because
the inclusion has full image.

For the parabolic pair $P$ adapted to the Cartan of $F$, suppose the split
part of $Q$ lies in that of $P$. In `tail_hasConnectedCentralizers` the
same projection maps the centralizer at $j+1$ onto the centralizer at $j$
for `CorootFamily.tail` in the connected zero Levi. Indeed, each remaining
coroot is unchanged as an ambient vector and belongs to the inner split
part. The split exponential of $Q$ fixes it by
`ad_splitPartExp_refinement`, so removing this factor preserves the
centralizing condition. Conversely each element of the smaller centralizer
fixes the first coroot by Levi membership and fixes the required remaining
coroots by hypothesis. It therefore lifts to itself. Connectedness follows
by continuous surjection.
