# Trace on a spherical discrete summand

`KPSummandProductTraceStatement` is a consequence of the finite product trace and outside level compression principles for a single irreducible discrete summand $X$. The group acts on a number field quotient of positive rank with finite invariant measure. Its local covers have locally homeomorphic projections and the lifted levels are open almost everywhere. An irreducible subspace $W$ for the pure archimedean subgroup is fixed by all level families away from some finite set.

Select a finite family of distinct finite places. At each one give an admissible irreducible isotypic model via a continuous group isomorphism to the local cover, together with a Haar measure. At all remaining finite places require an admissible irreducible isotypic model whose vectors fixed by the compact open lifted level form a line.

Write $\pi$ for the action on $X$ of the restricted product after deleting its archimedean coordinates. Let $P$ project onto the fixed space for families in the lifted levels equal to the identity at the selected places. Then $P\ne 0$. For any bounded $L$ commuting with $\pi$ and preserving $W$ with trace class restriction $Y$, and any Schwartz–Bruhat tests $f_p$ at the selected places, the product of their local operators composed with $LP$ is trace class with trace

$$
\left(\prod_p \Theta_{\rho_p}(f_p)\right) \operatorname{tr}(Y).
$$

Here `localProd` takes the places in the order of `Finset.univ.toList`. Its norm and orbit continuity hypotheses are part of the conclusion. The formula concerns only a single summand and assumes trace class on $W$.
