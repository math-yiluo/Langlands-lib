# Iwasawa vertices on a stabilizer quotient

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.3,
p. 123 defines the logarithmic height by rational character norms
and extends it from the Levi to \(G=PK\). On p. 146 the factor
\(a\in M(F)\) does not change the weight. For the central projection
in §5.7 we also compare the weights on the two groups.

`IwasawaFamily` records the closed subgroups \(P\) in a common index
set, their continuous projections onto the rational points of the
affine Levi scheme, the inclusion of those points, and the
decompositions with a compact open subgroup \(K\). Given a linear
projection \(\pi\) to the relative real space, the raw vertex at \(g=ak\)
is \(\pi(-H_M(\operatorname{pr}_P a))\) for \(a\in P\), \(k\in K\).
Here `localHeight` uses natural logarithms of normalized character
norms. The first assertion in `IwasawaVerticesStatement` makes this
formula independent of the chosen decomposition.

Left multiplication by a Levi element can translate the whole family.
Fix an index \(p_0\) and subtract its vertex from all vertices. The
definition uses a representative of the left coset modulo a subgroup
of the Levi. The theorem identifies the convex-hull volume with the
original Arthur weight and gives right \(K\)-invariance of the
translated vertices.

Take a second family and a homomorphism \(j\) carrying its compact
subgroup and parabolics into the first ones. Suppose the projections
commute with a Levi morphism \(l\). The relative projections must
intertwine the dual of character restriction along \(l\) with the
chosen real linear equivalence \(e\). Then the translated vertices at
\(a j(h)\) for any Levi element \(a\) are precisely the images under
\(e\) of those at \(h\) on the covering side. The two subgroups used
for the left quotients can be different.
