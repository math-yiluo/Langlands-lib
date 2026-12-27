# Strict induction in the noncentral argument

This module gives a conditional variant of the reduction in James
Arthur, *A stable trace formula II. Global descent formulas*, p. 15 and
§2, pp. 18–25. It uses the elliptic recursion of *A stable trace formula
I. General expansions*, §7, on the extended bases.

`InductionHypothesis.strict_extension` transports the strict portion of
the p. 15 hypothesis using equality of derived dimensions and the
bijection on components. `MeasuredSystem.noncentral_strict_iff` proves
that on a noncentral fibre the endoscopic rational descent formula is
equivalent to comparison at the ambient index. The dimension statement
makes each contributing descendant strictly smaller. The measured system
supplies its central datum as a kernel. Comparison on its unipotent
indices then identifies the two inner sums. Ordinary descent supplies
finiteness and the value of the resulting sum.

`CharacterReduction.ProjectionData` specifies the hypotheses for the
second step. These are coverage of auxiliary settings, the simultaneous
local interpolation condition `ExceptionalCuts`, the invariant projection
identity (2.5) and bounded variation by liftable tests at noncentral
parts. Interpolation concerns the test evaluations in the two central
data separately. Its existence is an additional analytic question.

`ProjectionData.reduce` applies `proper_of_cuts` to a lifted family and
its projection. In the non-quasi-split case the proper integral gives
the endoscopic form. Its equality with the invariant integral follows
from comparison away from the centre for the lifts. In the quasi-split
case the endoscopic form is invariant by definition. Subtracting the
proper integral from the invariant integral gives the residual identity
(2.7), which vanishes on the indicated stably null tests. Local variation
extracts both assertions at the fixed character. This step uses only
strictly smaller cases of the global comparison theorem.
