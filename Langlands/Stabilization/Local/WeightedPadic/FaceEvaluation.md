# Evaluation of sections on an intermediate Levi

Let the induction from `N` to `X` factor through `M` with outer chart `L`,
inner chart `Q` and composite chart `P`. Assume the inclusions and twisted
origins compose and the radicals have the prescribed product decomposition.
Write `i` and `j` for the parametrizations of the full fixed spaces of the
composite and inner induction at zero twist.

`FaceEvaluation` says that the inner section `j(q(k)x)` at `y` is the composite
section `i x` at `L.i(y) k`, divided by the outer inducing factor
`L.root(y) / L.root(1)`. The point `k` runs through the compact subgroup of the
outer chart. This formula is the inverse of evaluation in normalized induction
in stages, as in `TwistedStages`.

`FaceEvaluationStatement` gives these maps for every ambient open level and all
sufficiently fine inner levels. The inner bound can be chosen uniformly in the
charts `P` and `Q` by controlling the conjugates of a neighborhood of the
identity under the outer compact subgroup.

For a fixed test, there is also an ambient level bound for a trace assertion.
Assume the ambient level lies in the common compact subgroup of `P` and `L`,
the inner compact subgroup maps into it, the height lattice is full and the
characters of `X` and `M` are admissible. At each unitary parameter assume
that the integrated actions of the test and its twisted normalized constant
term factor as `i U` and `j W`. Then operators satisfying `q(k) T = T' q(k)`
for every `k` satisfy
\[
 \operatorname{tr}(T U i)=\operatorname{tr}(T' W j).
\]
This is the pointwise trace calculation applied to the outer induction. The
use of zero-twist section coordinates lets the same maps compare operators at
every parameter.
