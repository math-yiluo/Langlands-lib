# Restricting measured maps to Cartan branches

`MeasuredBranchesStatement` combines two measure calculations for the
Cartan integrals in the ordinary comparison of AGIKMS, Appendix D.3,
pp. 183–185.

First, let $X,Z$ have topologies and measurable structures, with
measures $dx,dz$. Let $U\subset Z$ be measurable, with $X$ and $U$
nonempty. Give $U$ the pullback of $dz$ along its inclusion. Suppose
$f\colon X\to Z$ is a measurable embedding pulling $dz$ back to $dx$.
Take a measurable $A\subset X$ on which $f$ is continuous and has
values in $U$. For any measurable complex weight on $X$ bounded on
$A$, `RestrictionBranches` provides a `CartanBranch` with region $A$
and the given weight. Its parameter map is continuous on $A$ and
agrees there with $f$ after inclusion. The branch maps are inverse on
their pieces and the lift transports the restricted parameter measure
to $dx$ restricted to $A$.

Second, suppose $s_i\colon Y_i\to Z$ are finitely many measurable
embeddings with pairwise disjoint images. Give $Z$ the sum of the
pushforwards of measures $dy_i$. If $e\colon X\to Y_i$ is a measurable
embedding carrying $dx$ to $dy_i$, the pullback along $s_i\circ e$ is
$dx$. This supplies the measure hypothesis of the first calculation
for maps into individual components.
