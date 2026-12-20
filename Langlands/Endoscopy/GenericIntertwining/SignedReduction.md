# Induction over signed inversions for classical Weyl integrals

AGIKMS v3, §§2.1–2.3, reduce the coefficient of a product to maximal coefficients. This module gives a conditional version for nonarchimedean induction. The indices come from `ClassicalTable.Root`. The coefficients $C(r)$ are arbitrary complex numbers, so an application can compute them from the maximal steps before identifying them with local factors.

## Splitting one integral

For a split of a segment $X$ along $a:D\to E$ and $b:E\to P$, `LiftProduct.Split.Calibrated` requires the source Levi to be closed, a product chart carrying the product measure to the measure of the full integral, s-finiteness of the two factor measures, and smooth inducing actions with all three integral formulas. The intermediate functional is part of the split. The final functional of the second piece is pulled back by the map aligning the product lift with the given lift $w:D\to P$.

`Calibrated.eq_comp` applies `LiftProduct.eq_comp` to obtain
\[
 J_X=P(\operatorname{align})\circ J_b\circ J_a.
\]
The alignment uses the normalized action of the discrepancy of representatives. `Calibrated.reduces` composes the corresponding `WeylReduction` witnesses, concatenating their lists of coefficients in the same order.

## Induction

`SignedPermutation.Segments` indexes a class of operators with source and target functionals by the starting and ending signed block orders. The hypothesis `Splits` requires a calibrated split for each admissible final move with noninitial predecessor. The two pieces must belong to the indicated classes. This is a hypothesis on the actual lifts, operators, coordinates, measures and functionals. It does not assert a factorization of the operator.

Given a reduced path to a noninitial order, `ReducedPath.induction` uses the single-step case if the prefix ends at the initial order. Its list is then empty by the inversion enumeration theorem. Otherwise the split gives a shorter prefix and one maximal move. This proves two forms of the reduction.

* `ReducedPath.reduces` turns the single-step inner reductions into a full `Lift.HasReduction` with coefficient list $l.\mathrm{map}(C)$.
* `ReducedPath.coefficient` only needs the maximal coefficient identities. It uses the operator composition formula at each split. `coefficient_of_maximal` identifies the resulting product with the product over the signed inversion set, using existence and enumeration of reduced paths. With a Borel ambient measurable space, second countability and `Lift.TestStep` data at each maximal step, `coefficient_of_tests` derives the same identity by compact tests.

These results concern nonempty paths. They leave the geometric realization of the moves in a particular classical group, the integral formulas and the maximal comparisons as inputs.
