# Scalar action for a cut of a twisted segment quotient

Cut a block of size \(r\) after \(l\) coordinates, omitting empty
parts. The distinguished Levi element acts by the scalar \(a\) on
the initial part and by the identity on the complement. This
element is the identity when \(l=0\).

For a segment quotient twisted by \(\lvert\det\rvert^s\), the
normalized Jacquet module for this cut is zero or the cut has size
\(l=j\operatorname{rank}(\rho)\), where \(0\le j\le m\) and \(m\)
is the length of the segment. The distinguished element then acts
by the terminal \(j\)-member scalar multiplied by
\((\lvert a\rvert^{j\operatorname{rank}(\rho)})^s\). The formula
includes the identity scalar at the empty cut and the full central
character at the full cut.

The proof uses the ordered Jacquet factor formula through
`segmentJacquetFirstBlockScalar`. The determinant twist is trivial
on the cut radical, so the normalized Jacquet action acquires the
restriction of the twist to the cut Levi. The product formula for
the determinant of a block diagonal matrix gives the twisting
factor.
