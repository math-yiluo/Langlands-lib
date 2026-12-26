# A normalized value from bounded scalar tests

For the specialization at zero used in AGIKMS v3, §§1.7–1.8 and
Theorem 1.8.1, the following argument gives a sufficient condition on a
single complex line. The induced spaces may be infinite-dimensional.

`CompactTesting.BoundedTests` requires that for each input \(x\) and
each nonzero target vector \(y\), some linear form nonzero on \(y\)
be bounded on the output \(A(z)x\) along a set accumulating at zero.
The bound and the set can vary with the test. `BoundedTests.extend`
also assumes a finite expansion of \(A(z)x\) in fixed vectors with
coefficients meromorphic at zero on a punctured neighborhood, for each
input separately. On the span of these vectors every linear form gives
a meromorphic scalar. The bounded forms separate this span, so
`CompactTesting.extend_linear` extends the maps regularly to zero.
The extended maps agree with the original ones for every nonzero
parameter.

`LeviParabolic.FlatPicture.regularize` uses this argument on the
compact picture of \(r(z)^{-1}J(z)\). It assumes a meromorphic entry
\(J\), a scalar \(r\) meromorphic at zero, and bounded tests for the
quotient. `FlatPicture.expansion` provides the required finite expansion.
Both induced actions must be regular on every vector in the fixed
picture. For each group element, `intertwines_zero` then extends the
intertwining identity to zero. `onFibers` conjugates back to the actual
induced representations. Each fixed vector in a regular expansion gives
a flat output family.

`SameLeviFamily.exists_normalizedValue_of_boundedTests` applies this
construction for every ordered pair in the prescribed set of parabolics.
It assumes a flat picture and regular action for each parabolic, the
meromorphic family condition, meromorphic scalar normalizers at zero
and the bounded tests for each ordered pair. Arbitrary entries outside
that set can be set to zero. The common dense open set witnessing
`IsNormalizedValue` is the punctured complex line. Thus the construction
needs no uniform radius across inputs or parabolics.

This is a one-variable result. It does not supply the meromorphic
continuation, prove isometry or boundedness for particular normalizers,
or show independence of a choice of line.
