# Comparing the component sums in Levi coordinates

`weakComponents` proves [the comparison for the three multiplicity
patterns](WeakComponents.md). The two isomorphisms use the common
presentations argument of [`Signs.identifies`](WeakPacketProof.md).

Inclusion of residual sign vectors into ambient ones preserves the
weighted determinant condition. Reduction of multiplicities modulo two
does not change the scalar vector in $\mathbf F_2$. In particular, a good
block which disappears on reduction had even multiplicity and already
contributed zero to that vector. Thus on the residual space the composite
of inclusion and ambient projection has exactly the kernel of the
residual projection. It descends through that surjection to an injective
linear map $j$. The local map $k$ is obtained in the same way. The
localization square commutes on every lift, hence everywhere.

Write $F$ for the double indices in the regular case and the empty set
in the other two cases. In all three cases the sum consists of components
admitting a lift with entries one on $F$. For the exceptional cases this
uses surjectivity. This description restricts the ambient isomorphism to
an equivalence of the summation sets.

Take the preimage $x_0$ of a specified local component and a lift $a$ as
above. Translation $u\mapsto j(u)+x_0$ lands in the sum since every
residual vector vanishes on $F$. Conversely, for a lift $d$ witnessing
membership of $y$, the vector $d-a$ vanishes on $F$ and on every inactive
ambient index. Every active ambient index outside $F$ has odd multiplicity
by the three patterns. Thus $d-a$ is a residual sign vector, still
satisfying the determinant condition, and projects to a preimage of $y$
under translation. Injectivity follows from that of $j$. The inverse
equivalence sends $x_0$ to zero, and the commutative square gives the
local difference formula by linearity. This needs no choice of a base
component when the summation set is empty.
