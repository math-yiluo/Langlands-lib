# Contraction through the split torus in even special orthogonal type

`evenNilContraction` constructs the lattice before choosing the
contracting scalar or the nilpotent element.

## Passing to determinant-one isometries

In coordinates adapted to a flag let \(b\) be an integer weighting of
the axes with \(b_{i^{\rm rev}}=-b_i\). Reversing the sum of the weights
negates it, so the sum is zero. Thus the diagonal \(D\) with entries
\(p^{b_i}\) has determinant one. `NilContraction.lift` pulls the
conjugate \(k^{-1}Dk\) by a reducing isometry back through the matrix
coordinate equivalence. Determinant is preserved under this operation.
Invariance of the form and compatibility of vector and matrix coordinates
give preservation of the original pairing. Testing on axis vectors
yields the matrix isometry identity. This produces an element of
`evenPoints` even when the reducing isometry has unrestricted determinant.

## The common lattice argument

`NilContraction.fromAxes` takes the inverse image of a compact open
matrix subring under the Lie algebra coordinate map. This map is an
injective linear map between finite-dimensional spaces over the complete
field, hence a closed embedding. The inverse image is compact and open.
Convergence of powers gives integrality of the scalar (`NilContraction.integral`)
and norm less than one, so the norms of its integer powers strictly decrease
and \(j\mapsto p^j\) is injective on \(\mathbb Z\).

For the given nilpotent, `skewGrading` supplies the grading, its
orthogonality, the shift by two and homogeneous bracket lifts.
`weightFiltration` uses the nondegenerate trace pairing to give lifts
for elements of the entire positive filtration step. `gradedContraction`
now gives both inclusions, using the determinant-one lift above.

## Two coordinate systems

When \(d\) is a square, reindex and change to the hyperbolic basis
`wingBasis`. The full integral matrix ring contains the reducing
isometries and the degree projectors. Opposite factors of the diagonal
cancel in each summand of the split form.

Otherwise reindex and take the ring of endomorphisms preserving
`normVectors`. The defining monoid is also closed under addition and
negation by the additive subgroup property of the vector lattice.
The two middle weights are zero. A degree projector therefore keeps
both plane coordinates or annihilates both, and the diagonal acts
identically on the plane. The remaining pairings are sums of products
of opposite coordinates. This verifies the projector and isometry
conditions also in these coordinates.
