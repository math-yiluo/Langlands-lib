# Classical Whittaker equations from maximal moves

This is a conditional reduction of the classical equations in AGIKMS v3,
Theorem 1.8.1, along the lines of §§2.1–2.3 (pp. 38–42). It uses signed
orders for the blocks and the pair and residual factors of `PairAssembly`.

## Induction inputs

`SignedPermutation.MaximalSteps` refers to an actual operator between
normalized induced models, with a Whittaker functional on each end.
For the initial signed order, `Lift.Segment.Carried` requires a conjugator
of parabolics, a closed source Levi, a smooth inducing action, the Weyl
integral with probability measure and Jacquet formulas on the two related
cells. These give coefficient one by `Conjugator.coefficient_one`.

For any other order the input is a class of segments containing the given
operator and closed under the calibrated splittings of `SignedReduction`.
These require three integral formulas and the measure-preserving product
chart. For each maximal move the input can be a `WeylReduction` for the
single factor, or a `Lift.TestStep` with the Borel hypothesis. The latter
uses an outer test section and detection of the functional by its value
there. The choice may vary with the move.

`MaximalSteps.coefficient` applies the signed induction to these data and
rewrites the resulting product using any duplicate-free enumeration of the
inversions. Operator composition always follows the signed path. Only the
scalar product is reordered.

## Specialization

`PairAssembly.Steps` requires those inputs near a starting point $s$, on
a punctured neighborhood, with each coefficient evaluated from the given
Shahidi grades at the slope of its root. `Steps.comparison` matches these
grades to the table near $s$, uses meromorphicity of its product and
converts the inverse Arthur scalar normalization near zero to the table
normalization. It takes the analytic hypotheses on flat-section evaluations
from `Lift.LineEvaluations`.

`Steps.whittaker` uses the stability supplied by transport of the pair data
and the resulting product limit to specialize the comparison at zero.
`Steps.exceptional` instead starts with the residual lift from the conjugate
parabolic. It identifies the original normalization by the permutation of
root fields and the three punctured equalities of local factors. It then
translates the comparison by $L(\epsilon)$ before specialization. The
source functional is evaluated after left translation and the target has
the transported action.

The construction does not establish the geometric splittings, maximal
integral formulas, analytic continuation or parameter compatibility for
particular classical groups. These are hypotheses of the reduction.
