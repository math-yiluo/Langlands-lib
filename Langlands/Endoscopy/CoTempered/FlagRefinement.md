# Nested parabolics in the rational flag comparison

In the comparison of normalized intertwining operators in AGIKMS,
Theorem 6.5.1, the bottom flag refines the maximal parabolic of the
long image. This module constructs the refinement from the actual
parabolic subgroups of the two induced representations.

Write \(P=MN\) for the bottom parabolic and \(Q=LU\) for the maximal
one. The required containments are \(P\le Q\), \(M\le L\) and
\(U\le N\). `Series.split_inside` restricts the first decomposition
to \(P\cap L\). Indeed the projection to \(M\) already takes values
in \(L\), and uniqueness follows from the original projection formula.
`Series.split_radical` projects \(x\in N\) to \(L\). The remaining
factor belongs to \(U\), so the projected element still belongs to
\(N\). This proves \(N=(L\cap N)U\).

`FlagSeries.radicalLimit` uses contraction by the split component
cocharacter to put each compact subset of the rational radical into a
compact open subgroup. The closed subgroup \(U\) inherits the limit of
compact subgroups property. It gives the two unimodular moduli used in
normalized induction. The compact open cover of \(U\) also gives right
invariance for its given Haar measure.

`FlagTorus.Frame.Rectangle.reflection` obtains the two Levi actions
from the actual maximal and bottom lifts with matching representatives.
It uses positivity of the inner radical and disjointness of \(U\) from
the moved bottom radical. `nestedComparison` then applies the common
volume calculation and the comparison on the rectangle. The compact
projection condition, the single volume, matching embedding values,
the maximal analytic conditions and the individual normalization
formulas on the initial region are inputs.
