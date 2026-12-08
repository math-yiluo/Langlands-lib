# Open-subgroup orbits on left homogeneous quotients

Let \(G\) be a topological group, \(\Gamma\) a subgroup and \(U\) an open
subgroup of \(G\). For \(x\in G\), the map \(u\mapsto\Gamma xu\) identifies
the quotient of \(U\) by the stabilizer \(U\cap x^{-1}\Gamma x\) with the
right \(U\)-orbit of \(\Gamma x\) in \(\Gamma\backslash G\).
`openSubgroupOrbitMap` is the equivariant open embedding that realizes
this identification.

The relation for two representatives in the orbit is the left quotient
relation for the stabilizer. The open quotient projections and openness of
\(U\) make the resulting embedding open. Two orbits that meet agree by
right translation, so the complement is the union of the other open orbits.
Consequently, when \(\Gamma\backslash G\) is compact, each orbit quotient
is compact. If \(\Gamma\) is discrete, conjugation by \(x\) gives a continuous
injection from the stabilizer into \(\Gamma\), so the stabilizer is discrete.
