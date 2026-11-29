# Compatible relative split Iwasawa measures

For a dynamically represented parabolic and radical, with an
Iwasawa compact and a split component of the Levi, the theorem
`relativeParabolicMeasure` chooses one sigma-finite split Haar
measure for both the norm-one group and its rational parabolic
quotient. Haar on the radical is prescribed, the intrinsic
norm-one Levi uses its canonical Haar, and the compact uses Haar
probability. The split measure carries the inverse parabolic
modulus.

The map `normOneRelativeParabolicGroupCoordinates` continuously
multiplies these four coordinates in \(G(\mathbb A)^1\). The
proof composes the radical-first parabolic Haar formula, the
weighted Levi decomposition on the whole Levi, and the
parabolic-times-compact pushforward. This gives the group formula
with the same split measure used in the quotient formula below.

The map `normOneRelativeParabolicQuotientCoordinates` multiplies
a radical point, a relative positive split point, an intrinsic
norm-one Levi point and an Iwasawa compact point. It takes the
class of the product in \(P(F)\backslash G(\mathbb A)^1\).
`relativeParabolicQuotientMeasure` expresses the counting-normalized
measure there as the pushforward of the four coordinate measures.

The relative split coordinate is unrestricted. In the ambient
norm-one Levi, the rational lattice acts only in the intrinsic
norm-one coordinate, so the product of the split component and a
strict intrinsic Levi fundamental domain is a strict transversal.
For the parabolic, first move the Levi coordinate to that
transversal and then move the radical coordinate. The Levi
projection determines the rational Levi translation, and its
kernel on rational points is the rational radical. This proves
uniqueness of the parabolic translation.

Restrict the radical and intrinsic Levi factors to the strict
transversals and compose the measure pushforwards. The inverse
modulus remains a density only in the relative split coordinate.

This is the radical, relative split, intrinsic Levi and compact
measure used in (7.7), prior to restriction to the height region.
The source is P. Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, pp. 23–24.
