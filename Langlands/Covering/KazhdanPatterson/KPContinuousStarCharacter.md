# Extending continuous characters to the second realization

Kazhdan and Patterson pass from a character of the power-center preimage
to a character of the restricted product of the local maximal abelian
subgroups in *Metaplectic forms*, §II.1, pp. 107–109.
The construction is over a number field \(K\) and uses a homomorphic lift
\(\sigma\) of the rational embedding of \(\mathrm{GL}_r(K)\) into
\(\mathrm{GL}_r(\mathbb A_K)\). It uses the supplied topological group
structures on the local covers, with the lifted levels open at all but
finitely many places and each local projection a local homeomorphism.
Subgroups carry the topology induced by the adelic quotient topology.

`kpOpenPowerCenterInRationalProduct` packages the openness of
\(\widetilde H_{n,\mathbb A}\widetilde Z_{\mathbb A}\) in its product with
the lifted rational diagonal torus. The openness theorem assumes \(n>0\),
a primitive \(n\)-th root of unity in \(K\), and centrality of the power
center in the covered adelic torus. It implies continuity of a rational
character that agrees with a continuous character on the power center
and is trivial on the lifted rational diagonals.

The extension theorem starts with a continuous rational character with
these restriction properties and a restricted product
\(\widetilde H_{*,\mathbb A}\) of local maximal abelian subgroups containing
the power center. Choose a small subgroup of the adelic
torus with trivial archimedean projection. Every power of an element
in its intersection with the domain of the rational character has
character value within distance \(1/2\) of \(1\), so the character is
trivial on that intersection. Intersect both subgroups with
\(\widetilde H_{*,\mathbb A}\). Their multiplication map is open by the
adelic torus neighborhood factorization. The character on the first
factor, taken trivially on the second, descends through multiplication
and extends continuously to \(\widetilde H_{*,\mathbb A}\) by divisibility
of the complex units. Its restriction to the power center is the
original character, and it is trivial on the lifted rational diagonals
that lie in \(\widetilde H_{*,\mathbb A}\).
