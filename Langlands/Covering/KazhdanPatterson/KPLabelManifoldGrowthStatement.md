# Growth bounds for tests on the pure archimedean subgroup

`KPLabelManifoldGrowthStatement` adapts the countable bounds argument
of `KPTraceLevelGrowth` to a manifold test on the actual archimedean
subgroup of the cover. It requires no section at infinity. Fix a nonzero
invariant measure on the quotient, a label space, an archimedean test
and a joint finite level. Assume continuity of the restricted action and
that the archimedean convolution of each level vector has a continuous
representative bounded in norm by a constant times the absolute value
of one of a fixed sequence of continuous square-integrable functions.
Both the constant and the index may depend on the vector.

Then one can choose pointwise bounded linear functionals on the label
space representing the integrated action on the level vectors almost
everywhere for each such vector. Their squared norms have an integrable
majorant. This is the evaluation condition used in `KPLabelManifoldTestStatement`
when the label space is formed in a central sector. The growth estimate
itself is an assumption.
