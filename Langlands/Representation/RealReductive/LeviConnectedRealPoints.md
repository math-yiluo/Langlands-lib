# The complex hull of the full Levi

`ParabolicPair.leviGroup_isConnectedRealPoints_of_connectedRealPoints` transfers the connected-real-points
property to the full Levi \(Z_G(A)\). The full Levi in the real hull is the
centralizer of the split component of the Lie algebra. Surjectivity of the
ambient realization onto its hull lifts each centralizing unit to an element
of the full Levi by `centralizerRealReductive`. The density clause then
follows from `hullTorusCentralizer`, since the split Lie elements commute and
are fixed by the adjoint involution.

`ParabolicPair.complexLeviHull` is the complex Zariski closure of the real
Levi hull's identity component in the units of the complexified algebra.
The preceding density property identifies its real points with the real
Levi hull by `RealReductiveGroup.includeRight_mem_complexHull_iff`. In
particular `ParabolicPair.zeroLevi_toUnits_mem_complexLeviHull` places the
image of every element of the zero Levi in that same complex subgroup.

The inheritance theorem is the connected-real-points clause of
`LanglandsDecompositionStatement`. It uses the real hull form of Borel's
connectedness theorem for torus
centralizers, *Linear Algebraic Groups*, second enlarged edition, Corollary
11.12, printed p. 152. Source `borel-1991-linear-algebraic-groups-second` has
SHA-256 `7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`.
