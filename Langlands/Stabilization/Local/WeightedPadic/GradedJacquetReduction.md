# Graded lifts from normalized Jacquet traces

`TraceImage.Graded.reduction` proves [`Graded.Reduction`](GradedJacquetInputs.md).
Its seven premises are the normalized trace formula, finite chart reduction,
the irreducible tempered trace span, the tempered kernel criterion, twisted
density, pointwise Jacquet realization and the Mackey decomposition. The proof
keeps all seven as hypotheses. The theorem `withRealization` also gives the
induction maps explicitly and records the effect of every lift on admissible
twisted traces admitting a normalized Jacquet trace.

## Induction and the smaller intersections

Write $I_Q$ for `induce Q`, the transpose of the normalized constant term.
By `CentreInduction.NormalizedTrace`, it has the required values for
`IsInduction` at all imaginary parameters. Write $E_C$ (`piece C`) for the
span of the values of all the inducing series in a chart $C$. At parameter
zero `twistedInduction` constructs such a series for each irreducible
tempered pair. The zero twist leaves its trace unchanged, so
`Generation.IrreducibleSpan` gives
\[
 I_{C.Q}(\mathrm{tempered}(C.N))\subseteq E_C.
\]
The same inclusion works after choosing full lattice coordinates on any
strictly smaller admissible Levi by `hasLatticeCoordinates`. All of that
chart's series values belong to the proper layer by definition.

Suppose $f$ kills this proper layer. For every such smaller chart, the
preceding argument shows that the constant term of $f$ kills all tempered
traces there. `TemperedTraceStatement` gives zero normalized orbital
integrals. `TraceCriterion.normalized_zero_iff` passes to the full
centralizer measures. Now `TwistedDensityStatement` annihilates the
constant term against every covariant distribution. Passing to the span
proves `kills_lower`. In particular the remainder allowed in `Mackey`
needs no temperedness hypothesis.

## Removing redundant charts

Fix the dimension $n$. Take the charts from `Generation.FiniteCharts`
whose Levi has dimension $n$. The parameter translation and phase of
`Generation.Pullback` give a scalar multiple of a series value at each
parameter, hence membership in the appropriate $E_C$. Among subfamilies
dominating the finite family by inclusion of these spans choose one of
minimum cardinality (`extract`). If one chosen span lies in another,
erasing its index still gives a dominating family. Thus distinct selected
spans are incomparable. The construction permits an empty family.

## The normalized lift for one chart

`linearRealization` chooses tests by `Realization` on a basis of the Levi
test space, extends linearly and scales by a constant $c$. Equality on that
basis gives the equation `Transfers` on every admissible twisted operator
with Jacquet trace $t$. The ambient trace composed with the lift is $ct$.
`seriesTransfer` applies this to inducing series using the intertwining law
of `twistedInduction`.

For $C$ use $c=1/r$ where $r>0$ is its diagonal count in `Mackey`. For an
inducing trace $x$ in this chart, let $y$ be $1/r$ times the sum of the
leading terms of its Jacquet trace. Then $y$ is tempered in the span sense
and $I_{C.Q}y=x$, since every leading term induces to $x$. If $g$ kills
proper induction, `kills_lower` removes the remainder and gives
$x(Lg)=y(g)$. Both requirements pass together to the span by taking the
same linear combinations of the witnesses.

For an inducing chart $D$ of lower dimension the leading count is zero.
For a chart of equal dimension with $E_D\not\subseteq E_C$ it is also
zero. Indeed, a positive count would give a leading term for every series
value on $D$, putting each value in $I_{C.Q}(\mathrm{tempered}(C.N))$
and thus in $E_C$. With count zero the whole Jacquet trace is a smaller
term, so $x(Lg)=0$ for $x\in E_D$ on the same tests.

## Simultaneous witnesses

`simultaneous` is the submodule of distributions admitting the required
witnesses for the selected charts and lifts. Addition and scaling use
componentwise operations on the witnesses. For a generator of dimension
less than $n$, use zero in every component. Its trace already belongs to
`below M n` and all the lifted evaluations vanish. For a generator of
dimension $n$, take a selected span containing it. Insert the single-chart
witness there and zero elsewhere. The incomparability proved above gives
all the other evaluation equations, and the sum of inductions is exactly
the generator. The span inclusion now gives the assertion on
`below M (n+1)`, with no need for unique decompositions of its elements.
