# Simultaneous weighted cutoffs on a fixed support orbit

`OrbitExchange.FixedOrbit` records geometric hypotheses for combining `OrbitPatches` with the fiber criterion `OrbitExchange.Coarse` from `CoarseCutoff`. In a topological group let the closed subgroups $P,Q$ have ordered double cosets with open initial unions. Fix the orbit of $Pw^{-1}$ indexed by $i$. For a closed subgroup $M$ and a continuous group automorphism $\theta$ with continuous inverse, require that both tests
$$
Mg\in Mw^{-1}Q,\qquad M\theta(g)\in Mw^{-1}Q
$$
are individually equivalent to $Pg$ belonging to the chosen orbit, for every $g$. Require also a compact subgroup $H\le Q$ open in $Q$, with $\theta(H)\subseteq H$.

`Coarse.weighted_cutoffs` works in a locally compact, sigma-compact nonarchimedean group with $P\backslash G$ compact. It assumes `Coarse` for the model of smooth induced sections, the complex linear transform $T$, the subgroup $M$ and the twist $\theta$. In particular $P$ and $\theta(P)$ lie in $M$, and vanishing of a section on the fiber $M\theta(a)=Mg$ implies vanishing of its transform at $g$.

Write $A(g)=MgH$ for a patch of flags. For any section $x$ and complex weights $c$ on subsets of $M\backslash G$, there are finite sets $S_j$ of patches and sections $z_j$ such that both $z_j$ and $Tz_j$ are supported in the initial union through $i$. On the chosen orbit their evaluations are
$$
z_j(a)=1_{S_j}(A(\theta(a)))c(A(\theta(a)))x(a),\qquad
(Tz_j)(a)=1_{S_j}(A(a))c(A(a))(Tx)(a).
$$
For each such $a$ both indicators eventually equal one.

For a single patch in the coarse orbit, `avoid_patch` gives two disjointness conditions, one for each projection. Their compact forbidden sets have compact union disjoint from the patch. `Coarse.separate` surrounds the compact patch by a clopen set avoiding this union. `Coarse.cutoff` now gives both support bounds and restricts on the chosen orbit to the two required indicators. Finite linear combinations implement the weights, since patches containing a common flag coincide. Finally `finite_patches` gives eventual membership for each of the two projected flags. The argument only prescribes values on the selected orbit and permits arbitrary behavior in earlier steps of the filtration.
