# The adelic unitary quotient of the division datum

Let `D` be a central simple unitary datum with algebra `A`, and write `G₀` for
`D.rationalUnitaryGroupScheme`. The map `rationalUnitaryToUnits` sends a point of `G₀` to its
underlying unit in `A` after extension of scalars. It is defined by the natural maps on points
that forget the equation imposed by the involution.

If `A` is a division algebra, then `G₀` is anisotropic over `ℚ`. The proof uses the
inverse-right-regular weight calculation in `FiniteAlgebraDivisionSplitTorusCentral`. A
nonzero weight vector is a unit, so its eigenvector equation makes the inverse of each
point of the split torus scalar in the coefficient algebra. The base-changed involution
fixes that scalar, and the unitary equation forces its square to be one. For a closed split
subtorus, monicity then forces every rational point of the torus to square to one. A
coordinate equal to `2` would contradict this, so the splitting has empty index type.

The canonical split component is therefore a torus of rank zero. Its image in the adelic
point group is trivial, so the canonical quotient is the quotient by the rational points.
If `G₀` is connected reductive, its canonical split component is also maximal split, since
all split subtori have rank zero. The compactness proof applies Springer's central split
compactness theorem (`centralSplitCompactQuotient`) to that component and uses
`normOneQuotientHomeomorph` to identify the resulting compact norm-one quotient with the
canonical quotient. This gives the compact unitary quotient used in Clozel's ordinary trace
formula in §4.2 of *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), pp. 120–122.
