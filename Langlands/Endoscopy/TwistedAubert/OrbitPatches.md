# Compact open patches in a projected support orbit

This construction prepares simultaneous support cutoffs for a section and its transform as in `OrbitExchange`. It uses the ordinary double coset orbit and its subspace topology from `CosetOrbitHomeomorph`.

For subgroups $M,H$ of $G$, `patch M H g` is the set of flags $Mgh$ for $h\in H$. The patch contains $Mg$, and any representative of any flag in the patch defines the same patch. If $H\le Q$, the patch of $w^{-1}q$ for $q\in Q$ is contained in the orbit of $Mw^{-1}$ under $Q$. In a topological group, compactness of $H$ implies compactness of the patch by continuity.

Suppose $G$ is a sigma-compact topological group, $Q$ is closed and $Q\cap H$ is open in $Q$. In `finite_patches` the map $q\mapsto\operatorname{patch}(w^{-1}q)$ has open fibers by right invariance under $Q\cap H$. Cover each member of a countable compact cover of $Q$ by finitely many fibers. The finite sets of patches obtained by taking cumulative unions eventually contain the patch of each representative of every flag in the orbit. Indexing by the patches themselves removes duplicates.

`avoid_patch` assumes in addition that $G$ is locally compact, $P$ is closed and $P\backslash G$ is compact. Fix an ordered double coset decomposition for $P,Q$ with open initial unions. Let $w$ represent its $i$-th orbit. A continuous endomorphism $\phi$ sending $P$ into $M$ and $H$ into $H$ induces $F(Pg)=M\phi(g)$. Assume the full inverse image of one patch $A$ lies in the $i$-th orbit. Then there is a compact set disjoint from $A$ outside which every lift lies in the initial union through $i$, and every lift in the $i$-th orbit maps into $A$.

Indeed, on the orbit the inverse image of $A$ is open. It is the image of an open patch fiber under the open map $q\mapsto Pw^{-1}q$ to the locally closed orbit. Intersect an ambient open set inducing this relative open set with the initial union through $i$. The image by $F$ of the complement is the required compact set. This argument allows the ordinary and twisted projections to be treated separately before taking the union of their forbidden sets.
