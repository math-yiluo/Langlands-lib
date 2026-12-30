# Matching after independent outer averages

`ProjectedMatchingStatement` gives an orbital criterion for the
averaging step in the proper comparison for AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.3,
pp. 182–185, with the two independent target averages of Remark 1.6.2(3).
It uses the same group orbital coordinates as
[`ProjectedOrbitsStatement`](../Tempered/ProjectedOrbitsStatement.md).

Let $G$ and $H\times K$ be locally compact Hausdorff groups with Borel
Haar measures. Take topological group automorphisms $C,c,d$ of $G,H,K$,
respectively, with $C$ involutive. Consider a relation $M$ on pairs
of Schwartz–Bruhat tests on $G$ and $H\times K$.

`ProjectedRows` asks for two families of weighted group orbital lists
$A_j,B_j$ such that $M(f,s)$ means equality of $A_j(f)$ and $B_j(s)$
for all $j$. Require `CovariantOrbits` for each of the pairs
$(a,c\times 1)$ and $(b,1\times d)$, where
$(a,b)$ is one of $(C,C),(C,1),(1,C)$. Thus each inverse pair preserves
the measures and carries both lists at each index to lists at a common
new index in orbital coordinates. The new index can depend on the pair.

Under these conditions, $M(f,s)$ implies
$M(P_C f,P_{1\times d}P_{c\times 1}s)$, where
$P_u f=(f+f\circ u^{-1})/2$. The criterion concerns the group orbital
sums alone and makes no choice of Lie algebra representatives.
