# Picard families on composite étale tests

`PicardFamilyChartStatement` supplies a change of parameter used in
restricting the Picard component sheaves of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §5.5, pp. 98–99. The pointed applications
use the étale maps that forget the lift at a mark.

Take parameters \(a\) over \(A\) and \(c\) over \(S\) for the same
curve family and coefficient space. Suppose \(f:S\to A\) is étale over
the ground scheme and \(c\) is the pullback of \(a\). Fix a smooth
commutative group scheme over the coefficient space whose specializations
are affine on the geometric test curves of both families.

For a geometric \(p\) of \(S\), testing \(c\) at \(p\) and testing \(a\)
at \(f\circ p\) give the same parameter on the same curve, after
reassociating the structure maps and using the pullback identity.
`IsPicardChartEquiv` requires additive identifications which take each
component to that same class. It uses heterogeneous equality because
the expressions for the two component types have different indices.

The statement asserts stability of the assignments from torsors over
tests of \(A\), and existence and uniqueness of these identifications.
For every étale \(V\to S\) the assignments obtained from a single
torsor coincide under them with those obtained on the composite test
\(V\to A\). This is equality of sets of assignments, with no choices
of representatives in the conclusion.

For a sheaf on \(S\) with specified stalk identifications, representing
the locally realizable assignments of \(c\) is equivalent to representing
those of \(a\) on the chart. On this latter side `chartStalks` composes
the specified stalk identifications with the geometric comparison.
