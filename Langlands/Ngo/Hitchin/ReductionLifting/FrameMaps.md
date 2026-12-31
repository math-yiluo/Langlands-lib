# Descending an equivariant map of torsors

Suppose $P$ lives over $W$, $Q$ over $V$, and $b:W\to V$. On an fppf cover $U$ of $W$ let $p$ be a frame of $P$ and $q$ a point of $Q$ over the composite to $V$. If a transition $k$ for $p$ maps under $i$ to a transition for $q$, `Cover.descend` constructs an equivariant map over $b$ taking $p$ to $q$.

For each test scheme mapping to the total space of $P$, work on the covering sieve on which the base map lifts to $U$. Locally write the given point as $g p(u)$ and prescribe the image $i(g)q(u)$. Freeness and the transition identities show independence of this description. The resulting rule commutes with precomposition, so the subcanonical fppf topology gives a morphism. Checking on the same covers proves equivariance and the projection identity. `Cover.frame_ext` proves uniqueness from a frame using the same local description.
