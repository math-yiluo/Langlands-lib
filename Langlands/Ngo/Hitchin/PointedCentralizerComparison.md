# Centralizers on pointed charts over the regular base

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §6.1, p. 104,
one varies the mark in the description of the Picard components from
§5.5, pp. 98–99. `PointedCentralizerComparisonStatement` compares the
families used for this description with the original family. This
allows the two ground schemes to differ, for example after extension
to an algebraic closure.

Take two smooth curves over their respective ground schemes, parameter
schemes \(A,A_0\), coefficient spaces \(C,C_0\), and parameters \(a,a_0\).
Suppose \(s:A\to A_0\) and \(t\) on the curve families form a cartesian
square, and \(p:C\to C_0\) intertwines the parameters via \(t\).
Assume a map \(r\) of the generically regular opens over \(s\).

For a toral map to \(C\) and a mark on the first curve, let \(S\) be
the pointed space and \(D\) the original generically regular open in
\(A_0\). The map \(g:S\to D\) forgets the lift and applies \(r\).
There is a unique comparison of the family over \(S\) with that over
\(D\) satisfying the following properties.

* It lies over \(g\), gives a cartesian square, and agrees with \(t\)
  after mapping into the family over \(A_0\).
* The pointed parameter and the original restricted parameter again
  commute with \(p\).
* For any commutative group scheme on \(C_0\) and an identification
  of the group on \(C\) with its pullback by \(p\), the centralizer
  on the pointed family is isomorphic to the pullback of the original
  restricted centralizer.

The uniqueness concerns the map of curve families. The last assertion
is existence of an isomorphism of commutative group schemes.
