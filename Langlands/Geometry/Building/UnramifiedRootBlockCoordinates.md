# Intrinsic point-to-Lie coordinates of root blocks

`extendPointLie` extends an additive map on the points of a subgroup by zero
away from the subgroup. On the subgroup the extension still respects products
as sums, and injectivity of the additive map identifies its zero with the
identity point. For a split torus in a smooth affine ambient group over a field,
`rootVectorLie` uses the intrinsic weight identification of a nonzero character
without higher roots as this additive map.

`IsBlockVectorLie` describes the first point coordinate of a root block in
the generic Lie algebra. On the original root group it is additive with kernel
the doubled root group. It has weight \(a\) and satisfies the infinitesimal
torus commutator condition modulo the doubled root subgroup functor. For a root
without higher roots, the intrinsic vector coordinate has this property because
its commutator discrepancy is the identity. When the double is a root, the
coordinate comes from the quotient point-to-Lie map. The quotient kernel and
its representative comparison verify the same characterization.

`exists_blockVectorLie_of_models` works over the maximal unramified field of
a nonarchimedean local field, with building data for a smooth affine connected
reductive group and a relative root with no multiples of order at least three.
Fix an affine representative of the root group and a family of smooth models
whose integral points map onto the blocks at each nonnegative depth. The theorem
chooses a single first coordinate for all the depths. The central coordinate is
the vector-root comparison of the doubled character. At a depth \(t\), the
differential image of the Lie lattice is exactly the sum of the first coordinates
from \(U_{a,x,t}\) and the central coordinates from the doubled factor at \(t\).
For a multipliable root this follows from the Heisenberg lattice comparison.
When the doubled factor is trivial it follows from the vector-root lattice
comparison, with the central contribution zero.
