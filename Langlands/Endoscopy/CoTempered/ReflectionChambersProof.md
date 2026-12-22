# Continuation and comparison in both orientations

`reflectionChambers` proves `MainDiagram.ReflectionChambersStatement`. In
`raw` the theorem `reflectedDenominators` supplies two families with
cleared compact coefficients. Use its integral identities on the whole
right half-plane, an open set containing the real point one larger than
the lower bound. The auxiliary `as_lift` writes any representative as its
product with the identity to instantiate the two group arguments of that
theorem. It makes no assertion about the Tits factorization of the lift.

For `compare_entry`, take the open set on which the proposed same-Levi
entry has its integral formula. There `weylDecomposition` identifies the
realized Weyl integral with the left translate of the realized same-Levi
integral. Multiplication by the Weyl scalar, factored as the left scalar
times the same-Levi multiplier, gives equality of the normalized families.
`compactSpecialization` extends this to equality near zero off zero by
using the cleared compact coefficients. The proof uses only the specified
entry of the proposed family.

For the forward direction `gradedEntireQuotients` and `arthurMultipliers`
supply the denominators and the scalar identity of §A.6. For the return
direction multiply the Weyl and left numerators by the correction unit,
leaving the denominators unchanged. Apply `raw` on the line with sign
reversed. Negation reverses the slope of the exponential line, and the
induced equivalence of dependent function spaces lets both families be
written as functions of the original parameter. In `cleared_flip`, compose
the denominator and each numerator with negation, transporting the test
vector from zero to negative zero by the compact chart. Both integral
identities then hold on the left half-plane by double negation. The two
copies of the correction unit occur on opposite sides of the same scalar
identity, so `compare_entry` applies again.
