# Specialization in the compact picture

`Langlands.Endoscopy.CoTempered.MainDiagram.compactSpecialization` proves
`CompactSpecializationStatement`. This is a compact-picture argument for the
normalization and specialization in AGIKMS §6.5. It separates comparison on
the punctured parameter line from the assignment of an operator at zero.

## Punctured comparison

Fix a section at zero, a point of the compact subgroup and a functional on
the target inducing space. If the two resulting coefficients have entire
numerators \(p,q\) and denominators \(d,e\), then \(ep-dq\) vanishes on the
comparison open set away from the two zero sets. Each denominator is nonzero
on some punctured neighborhood of each point. The identity theorem gives
\(ep=dq\) everywhere. Near zero the same two denominators can be cancelled
for **all** tests on a common punctured neighborhood. Dual separation,
injectivity of compact restriction and surjectivity of the chart then give
equality of the operators.

## Existence and equivariance of the value

For a fixed input, choose an open subgroup fixing it and intersect with the
compact subgroup \(K\). Both charts and the intertwiner preserve these fixed
vectors. Target admissibility puts the outputs in a finite-dimensional
space. `compactCoefficients` writes every algebraic test on the output as
a finite sum of compact evaluations. The common denominator thus gives
meromorphy for each such test. The frequent isometry hypothesis now lets
`UnitaryGerm.exists_value` extend the family to a linear map at zero.

To prove equivariance, transport the action of \(x\) to the chart at zero.
If \(J\) fixes an input, the transported images are fixed by
\(K\cap x(K\cap J)x^{-1}\). Admissibility again gives a finite-dimensional
space. At \(k\in K\), write \(kx=pj\) by Iwasawa decomposition. The
transformation law for sections expresses the evaluation as a constant
vector times the exponential from the inducing line at the Levi projection
of \(p\). These analytic tests separate vectors by compact restriction.
The subspace of analytic tests therefore has zero coannihilator, hence is
the full dual. The action specializes to its usual action at zero.

Apply `UnitaryGerm.Value.limit_comp` to the two sides of the intertwining
law in the charts. Cancellation of the intermediate charts identifies the
punctured coefficients. Uniqueness of limits and dual separation give the
intertwining law for the specialized linear map.

## Changing the central fiber

Replace the original family at zero by this intertwiner. Multiplying the
common denominator and every numerator by the parameter preserves the
clearing identities wherever the new denominator is nonzero. Each extended
coefficient now agrees with the chart coefficient also at zero, hence is
analytic there. `Series.holomorphic_iff` gives analyticity for compact point
tests, so their punctured limits agree with their assigned values.
