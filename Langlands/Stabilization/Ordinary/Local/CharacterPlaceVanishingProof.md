# Proof of vanishing in character coordinates

`characterPlaceVanishing` applies `regularPlaceVanishing` with the remaining
coordinate group equal to the range of `coordinates D W`.

Take the support $S$ to be the union of the three distinguished upper
places with all conjugates of $W$. Conjugation preserves the place below,
so every member of $S$ lies above $V$. `torusCoordinates` gives support
on $S$, continuity on pure tensor norms, and vanishing on each distinguished
insertion. These facts pass to the range by the subspace topology and
extensionality of subtypes.

By `fullPlaceTopology` each of the three local norm maps is continuous
in its own character topology. The matching hypotheses identify those
topologies. Together with the insertion identities and membership in $S$,
this verifies `Retained` at all three places.

Write $b$ for the map to the range and $A$ for the regular set at $P$.
By `torusCoordinateRegularity`, the remaining regular set is open.
Its preimage $B$ under the inclusion of the range is therefore open
in the range, exactly where continuity of $k$ is assumed.

For $x=\operatorname{principal}(a)$, membership of $x_P$ in $A$ implies
rational regularity of $a$ and hence $b(x)\in B$. The same implication
lets us use the assumed equation
$$
e(x_P)+e(x_Q)+e(x_U)+k(b(x))=0
$$
when `regularPlaceVanishing` supplies a principal image with zero
`outsideValues D V` and all three projections in $A$. The proof passes
the continuity assumptions and $e(y)+e(-y)=0$ on $A$ directly to that
theorem, which gives $e(y)=0$ for every $y\in A$.
