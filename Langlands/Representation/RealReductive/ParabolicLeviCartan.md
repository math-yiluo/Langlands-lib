# The Cartan centralizer in a complex Levi

`ParabolicPair.complexLeviCartanCentralizer` is the subgroup of the complex
full Levi whose elements commute with the complex images of the vectors in a
Lie subalgebra of the identity component of the zero Levi.

The full Levi centralizes the split subspace. This extends to its complex
hull because each coordinate of \(zj(a)-j(a)z\) is a complex linear
polynomial in \(z\), where \(a\) is in the split subspace and \(j\) is the
real-to-complex inclusion. Inclusion of the real Levi hull in the ambient
real hull maps identity components into one another, so the complex Levi
hull is contained in the ambient complex hull as well.

`exists_cartan_with_complexLeviHull_centralizer` transfers a compact Cartan
of the identity component to the full zero Levi using
`identityComponentSubalgebraEquiv`, which preserves its vectors in the
ambient algebra. The direct sum with the split subspace is an ambient Cartan
by `exists_cartan_sum`. Within the complex Levi, centralizing that direct sum
is equivalent to centralizing its compact summand.
