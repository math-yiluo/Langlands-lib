# Combining branches across the target Cartans

Let $X$ and the finitely many $Y_j$ be topological spaces with Borel
measures $dx,dy_j$. Give $Z=\coprod_j Y_j$ its Borel structure with
measurable diagonal. Take a nonempty open $U\subset Z$ and suppose
$X$ is nonempty. Fix a relation $R$ between $X$ and $U$ and a complex
weight $W$ on pairs.

Suppose each component has finitely many measure-preserving
homeomorphisms $e_k\colon X\to Y_j$ with open regions $A_k$. For a
parameter $(j,y)\in U$, the pair with $x$ is related exactly when
$x\in A_k$ and $e_k(x)=y$ for some $k$ in that component. Each map has
a measurable weight on $X$, bounded on $A_k$, giving the prescribed
weight there whenever the output lies in $U$.

`CartanFamiliesStatement` gives a single finite family of invertible
Cartan branches for the pullback to $U$ of the sum of the component
measures. Every branch parameter is continuous on its region and
gives a related pair with the specified weight. A pair is related
exactly when one and only one branch realizes it. The proposition
`distinct` controls an additional conclusion. If it holds, the
hypotheses require distinct active values in each component and the
result gives open branch regions.

This assembles the measured graphs for a fixed source Cartan in the
ordinary comparison of AGIKMS, Appendix D.3, pp. 183–185. The extra
openness conclusion is used for the stable relation on the target.
