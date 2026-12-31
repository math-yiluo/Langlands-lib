# From orbit traces to the uniform leading terms

The theorem `Cells.reduction` proves `Cells.Reduction` from
[GradedMackeyCells](GradedMackeyCells.md). It deduces `Graded.Mackey`
from four hypotheses about general admissible data, namely `Expansion`,
`FullOrbit`, `ProperOrbit` and `ParabolicConjugation`.

## The uniform multiplicity

Write $C$ for the target chart and $D$ for the inducing chart. The set
of double cosets $P_D\backslash G/P_C$ is finite by
`GroupScheme.representedParabolicDoubleCoset`. Take $r$ to be the number
of leading classes in the subtype of fixed classes. This uses only the
two charts. In the diagonal case, the class of the identity is fixed and
the identity isomorphisms with trivial shift witness that it is leading,
so $r>0$. Each leading class supplies a group scheme isomorphism from the
target Levi to the inducing Levi. Their Lie dimensions agree by
`Lie.dimension_eq_of_iso`. Thus strict inequality forces $r=0$.

## The trace at a parameter

Choose a representative of every fixed class, using a witness of
`Leading` whenever possible. Apply `Expansion` to the inducing pair
at parameter $s$. The ordinary action incorporates the imaginary twist
and the origin operator stays unchanged. The required compact model is
[series_model](GradedMackeyModel.md). The sum of the resulting distributions
satisfies `IsJacquetTrace` for the given induced action on its actual
radical coinvariants.

For a leading representative, `FullOrbit` gives the transported trace.
[Transport of temperedness](GradedMackeyTransport.md) puts it in the
tempered span. By `ParabolicConjugation` its induction through $C$ equals
the induction of the parameter twist through $D$. To identify the latter,
`induce_series` rewrites the trace by `TemperedOmega.trace_imaginaryTwist`
and applies `InductionTrace.inductionTrace` with the twisted Iwasawa,
entry and kernel formulas. The test downstairs is the chart's normalized
constant term, as required by the dual map defining `induce`.

For a nonleading representative, `ProperOrbit` gives either zero or
a generator of `lower`. Finally `split_sum` enumerates the leading
subtype by `Fin r` and partitions the finite sum by the leading predicate.
Subtracting the enumerated sum therefore leaves a sum in `lower`.
