# Critical neighborhoods on the orbit quotient

Write $j(T_x g)=g^{-1}\cdot x$. This continuous injection intertwines right translation by $k$ with the action of $k^{-1}$. For any open subset containing the points over the finite intersection of the orbit with the Cartan of $y$, `orbit_separation` gives $\sigma>0$ such that
$$
\|[y,j(p)]\|^2\leq \sigma\|j(p)\|
$$
implies that $p$ belongs to this subset. Indeed, all the finitely many quotient points stay inside the subset when translated by elements sufficiently close to the identity. The separation result in `StationaryGeometry` and injectivity of $j$ then suffice.

Given $z=g\cdot x$ in the intersection, `orbit_chart` transports the exponential chart from the quotient by $T_y$ to the quotient by $T_x$. It uses $T_y=T_z$ and then the inverse of the homeomorphism induced by left multiplication by $g$. Coherence identifies the transported quotient measures. Restricting and mapping the measures along these homeomorphisms preserves the chart density, and the resulting chart $c$ satisfies $j(c(w))=e(w)^{-1}\cdot z$.
