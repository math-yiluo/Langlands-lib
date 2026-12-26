# Proof of the comparison with an external Hilbert sum

`sumEquivalence` proves `SumEquivalenceStatement`. It applies the statement's
premises `TraceEquivalenceStatement` and `TraceMatchStatement` to the space
`lp K 2` and uses no proof of either premise.

For each test, its uniform bound allows the coordinate operators to act
diagonally on `lp K 2`. Testing against vectors in a single coordinate
identifies the adjoint of this action.

Choose Hilbert bases of the individual spaces. Their single-coordinate images
are orthonormal, and a vector orthogonal to every image has zero coefficients
in each coordinate. This gives a Hilbert basis indexed by the dependent sum.
For a trace-class diagonal operator the basis trace formula
`operatorTraceBasis`, grouped by the first index, now gives the sum of the
individual traces.

For a general test `a`, apply the character hypothesis to `star a * a`.
In each summand the real part of its trace is the sum of the squared norms of
the images of basis vectors under `a`. Summability across the summands and
nonnegativity give summability on the dependent sum. By basis independence,
`hilbertSchmidtBasisIndependence`, the diagonal operator is Hilbert–Schmidt.
Consequently every product of two tests acts by a trace-class operator on the
Hilbert sum, by `hilbertSchmidtProductTraceClass`.

Restrict to pairs for which the diagonal operator is trace class. They form a
star algebra by the ideal properties `isTraceClass_add`, `isTraceClass_smul`,
`isTraceClass_precomp` and `isTraceClass_adjoint`. The grouped trace formula
gives trace equality there. A vector killed by all products is zero, by
applying the original zero common kernel hypothesis twice, coordinatewise on
the sum. Thus `TraceEquivalenceStatement` with `TraceMatchStatement` gives a
surjective isometry intertwining the restricted pairs. For any original test,
the defect of intertwining is killed by each restricted operator, since
multiplication by that operator stays in the restriction. The same common
kernel argument annuls the defect.
