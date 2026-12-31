# Prescribing a comparison in a frame class

Let $G$ be a multiple group over a field $k$ of characteristic zero and
assume `G.IsK`. Fix a frame $q$ in the specified class and distinct
indices $i,j$. For any $g\in G_j(\bar k)$, `FrameInnerChangeStatement`
gives another frame $f$ in this class such that
$$
 f_{ji}=\operatorname{Int}(g)\circ q_{ji}
$$
as isomorphisms over $\bar k$. The equality is tested on every scheme
equipped with a map to $\operatorname{Spec}\bar k$. Other comparisons
may change too. The diagonal comparisons are identities, which explains
the restriction to distinct indices.

This is a consequence of the structure in `Frame` used for Arthur,
*A stable trace formula I. General expansions*, §4, pp. 51–53. It permits
a geometric conjugator to be absorbed into a choice of frame when
transporting a Levi. The frame class uses changes from simply connected
covers, so applying an arbitrary geometric inner automorphism requires
lifting it modulo the centre and respecting the cochains.
