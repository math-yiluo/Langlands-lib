# The norm-one Harris coefficient differential

The coefficient representation on the unitary matrix group is the real
coefficient representation pulled back through the Harris chart. Its Lie
action is obtained by restricting the canonical coefficient differential
to the multiplier-zero subalgebra.

An entrywise differentiable curve in the unitary group through the identity
lifts to a point over the algebra of complex-valued curves differentiable
at zero. The matrix inverse is differentiable at the identity, so the
matrix of curves is invertible over this algebra. The unitary equation
identifies the inverse with the signature adjoint and shows that the
tangent is skew. The split group comparison identifies evaluation with
the chosen real group point and the first-order jet with the
multiplier-zero tangent point. Naturality of the algebraic action then
gives `isHarrisUnitaryDifferential_unitaryCoefficientLie`.

The compact group restriction agrees with the action transported along
`harrisNormOnePairInclusion`.

For the irreducibility statement, assume that `W` is finite-dimensional
over `L` and that `ρ` is irreducible after scalar extension to `ℂ`
(`IsIrreducibleCoefficient D ρ`). The full Lie algebra is the sum of the
multiplier-zero subalgebra and the split central line. Under these
hypotheses `isIrreducible_coefficientLie` makes the full coefficient Lie
action irreducible, and `coefficientLie_central_scalar` shows that the
generator of the split central line acts by a scalar. A subspace stable
for the norm-one Lie action is therefore stable for the full Lie action,
so the norm-one Lie action is irreducible as well
(`isIrreducible_unitaryCoefficientLie`).

The proof takes an explicit finite-dimensionality instance. For these
algebraic coefficients, `harrisIrreducibleCoefficientFinite` supplies this
instance from `IsIrreducibleCoefficient D ρ`. The role of irreducibility
is illustrated, for `L = ℂ`, by the direct sum of the trivial character
and the similitude multiplier. There the multiplier-zero Lie action
vanishes, while the split generator acts with the two distinct
eigenvalues `0` and `2`. The line through `(1, 1)` is therefore stable
for the multiplier-zero Lie action but not for the full Lie action.
