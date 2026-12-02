# Lie lattices in Heisenberg coordinates

Fix a Heisenberg normal form for a root group \(U\) with a represented
doubled root group \(U_2\). The chart uses natural vector coordinates on the
supplied quotient and on \(U_2\), with a bilinear cocycle in those coordinates.
Let \(M\) be an integral model of \(U\) over a domain with fraction field \(k\).
`HasIntegralUnitScalings` means that for each integral point with coordinates
\((v,w)\) and each base ring unit \(c\), there is an integral point with
coordinates \((cv,c^2w)\).

In `mem_lieLattice_iff_exists_point_coordinates`, the model is smooth, the
base ring is a discrete valuation ring with infinite residue field, and
homomorphisms of generic fibres preserving integral points extend from
smooth models. Assume the integral unit scalings, that a nonzero multiple of
every vector coordinate occurs among integral points, and that the points
with zero vector coordinate belong to the model exactly when their central
coordinates lie in a specified full lattice. Then a generic tangent lies in
the Lie lattice precisely when its vector coordinate occurs on an integral
point and its central coordinate occurs on an integral point with zero
vector coordinate. The two points can be chosen independently.

The proof uses the chart results for scalar extension with the identity
extension of \(k\). The vector coordinates of integral points are additive
and stable under units. Since every base ring element is a sum of two units,
they form a submodule. Each vector coordinate is a regular function with a
common denominator on the integral points, which bounds the submodule inside
a finitely generated module. The spanning hypothesis makes it a full lattice.
Its matrix and the central matrix give the adapted chart model by
`exists_adaptedChart_of_subgroup`. The comparison of smooth models with equal
integral points identifies the tangent lattice with the two coordinate
lattices. The adapted chart point formula realizes every vector in the first
lattice by prescribing its quadratic central term. In vector coordinate zero,
the central lattice already describes the integral points.
