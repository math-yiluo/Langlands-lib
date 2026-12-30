# Independent measurements in the rational descent sum

This module derives a summation rule for the invariant descent in Arthur,
*A stable trace formula II. Global descent formulas*, §1, (1.4), pp. 11–16,
using the raw projections of *A stable trace formula I. General expansions*,
§2. It keeps the original ambient orbital vector fixed. Different rational
classes over its semisimple part may use different measured presentations.

`MeasuredOrbit.ProjectionData` packages the ambient hypotheses. These are
triviality of the character on bounded subgroups outside $S$, admissibility,
hyperspecial levels outside $S$ satisfying the adelic condition, elliptic
inputs and projection over the given semisimple class. The function
`ProjectionData.values` is the resulting raw projected mass in each rational
class. Its support is finite by the finite projected expansion. A nonzero
mass gives a bounded lift, so values vanish on classes admitting none.
`ProjectionData.sum` recovers the ambient invariant elliptic coefficient for
every choice of outer representatives. Each nonzero mass has indicator one.
These facts use only the ambient data.

`MeasuredOrbit.Selection` requires, at each class admitting a bounded lift,
a measured presentation with `MeasuredOrbit.Inputs` whose `value` gives
the selected number. The inner sum uses all the descendant unipotent basis
labels in the indicated component. Its factors `lineScalar` are supported
on a finite set by `finite_lines`, using the conjugate lines furnished by
the representative ratios, inner test closure and positivity hypothesis.
The component denominator is the order of the quotient of rational points.

Assume the descendant levels and unipotent raw projection statements.
`eq_value` identifies each such value with the projected mass using
`MeasuredOrbit.fibreValue_of_inputs`. Consequently, if every bounded class
has such a presentation, the selection vanishing on all remaining classes
exists and is unique (`unique`). No lower bound on $S$ beyond the hypotheses
enters this identification.

`eventually_descent` allows arbitrary selected values on classes without
bounded lifts. For sufficiently large $S$ depending only on the ambient
extension, `RationalFibre.eventually_boundedRep` gives a bounded lift
whenever the outer indicator is nonzero. The weighted function therefore
agrees with the weighted projected masses for every outer representative.
This proves finite support after weighting and the claimed formula
`HasRationalSum` for every selection.
