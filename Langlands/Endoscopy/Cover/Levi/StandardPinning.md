# Standard Levi with inherited simple-root maps

Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), §6.2 p. 1280, chooses the standard Levi in
the pinned complex dual group with simple roots dual to the transported
simple roots of $M$. The pinning is inherited from the ambient group.
The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

`LeviStandardPinningStatement` formulates this construction for any split
pinned group over a field. In the dual application $P,R$ are the duals of
the smaller and larger root data on the common maximal torus. The embedding
`e` matches both roots and coroots, and both pairings are the same on the
common lattices. The condition $e(a)\subseteq b$ on the two bases is
explicit. This requires a compatible choice of positive systems, as obtained
by taking the ambient Borel inside a parabolic with the indicated Levi.
Inclusion of the two Borels alone need not give the required simple roots.

The equivalence $f$ numbers the ambient pinned datum by $R$ and preserves
the base. The conclusion realizes the subsystem by the scheme centralizer
of a dominant cocharacter $\nu$ with zero roots exactly the indicated
subsystem. Any cocharacter of this torus with the same zero roots gives
the same subgroup functor. This is uniqueness for the chosen standard
position. The statement allows the whole group and the torus as endpoints.

The closed inclusion $j$ identifies the Levi torus with the ambient torus
via $t$. The Levi numbering $g$ matches the base $a$ and carries character
pullback along $t$ to the identity in the common coordinates. For each
simple root the normalized additive map followed by $j$ equals the ambient
map at the specified index. This records the parameter as well as the
root subgroup. The statement isolates the split construction, leaving the
Galois actions and the comparison of different standard positions separate.
