# The trace Casimir ordered along the rank-one parabolic

Let \(a\) and \(b\) be distinct Witt coordinates in a matrix of size \(n\),
and let \(M\) be their complement. Write \(E_{ij}\) for the matrix units
and also for their images in the enveloping algebra. The split generator
is \(H=E_{aa}-E_{bb}\) and the other distinguished diagonal generator
is \(T=E_{aa}+E_{bb}\).

`RankOneMatrixCasimirProjectionStatement` expresses the element
`traceSquare n` as
\[
\tfrac12 H^2-(|M|+1)H+
\left(\tfrac12 T^2+\sum_{i,j\in M}E_{ij}E_{ji}\right)+
2\left(E_{ab}E_{ba}+
\sum_{i\in M}(E_{ai}E_{ia}+E_{ib}E_{bi})\right).
\]
The two parenthesized terms are `leviTraceSquare` and the term doubled
in `positiveTraceSquare`. The first factors in `positiveTraceSquare`
come from `centralRoot`, `upperRoot` and `lowerRoot`, the positive root
vectors of the rank-one grading. This order makes the formula applicable
when evaluating left-covariant vectors at the identity, where a positive
root on the left can be killed by the evaluation map.

The identity follows from `traceSquare_eq_sum` and the matrix-unit bracket
relations. The proof splits the two index sums into the coordinates \(a,b\)
and the subtype `Middle a b`. It combines each positive pair with its
opposite by commuting the factors in the opposite product. This subtracts
\(E_{aa}-E_{bb}\) from the pair \((a,b)\). For each \(i\in M\), the pairs
\((a,i)\) and \((i,b)\) together subtract
\((E_{aa}-E_{ii})+(E_{ii}-E_{bb})=H\). The proof also rewrites
\(E_{aa}^2+E_{bb}^2\) as \((H^2+T^2)/2\) by expanding the squares.
`card_middle_add_one` counts the complement by erasing \(a\) and \(b\),
so the coefficient of \(-H\) is \(n-1\).
