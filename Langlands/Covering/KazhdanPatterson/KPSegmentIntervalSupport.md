# Integral coordinates on a genuine cuspidal line

`KPCuspidalSegment.lineClass` associates to an integer the rank-tagged
isomorphism class of the corresponding real-power twist of the base.
To compare two integers, place both in a finite interval on that line.
`KPCuspidalSegment.supportEquiv` makes the enumeration of that interval
injective, so an equality of classes identifies the positions and the
integers. A presentation with start \(a\) and length \(k\) has as
support the image of the half-open integer interval \([a,a+k)\).

For segments on the common line with beginnings \(a\le b\) and ends
\(a+k\le b+l\), the intersection is the image of \([b,a+k)\).
When \(b\le a+k\), the union is the image of \([a,b+l)\), realized by
an interval presentation on the same line. At \(b=a+k\), the interval
for the intersection is empty. The proof uses image preservation of
unions and injective image preservation of intersections.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
representations of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087.
See §7.1, Definition 7.1, p. 1082 (PDF p. 42), for the integer
coordinates and Proposition 7.4 and its preceding paragraph, p. 1083
(PDF p. 43), for the union and intersection in precedence order.
The retained source is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
