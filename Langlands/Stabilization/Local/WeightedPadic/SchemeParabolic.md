# Rational coordinates for a twisted parabolic

`SchemeParabolic X M i z` isolates the algebraic data needed to build
`SimultaneousTransfer.LeviCoordinates` for two source spaces over a
nonarchimedean local field. It specifies a parabolic \(P\) in the ambient
group, a rational Levi inclusion inducing \(i\), and a geometric unipotent
radical \(U\) such that multiplication \(M\times U\to P\) is an isomorphism.
The twist on \(M\) intertwines with the adjoint action at \(z\) under \(i\).
For each \(m\in M(F)\) the data include a scheme automorphism of \(U\)
inducing the adjoint action at \(i(m)z\).

`SchemeParabolic.toCoordinates` takes a compact open subgroup \(K\) of the
ambient rational group. It uses \(m\mapsto i(m)\) and \(m\mapsto i(m)z\)
as the ordinary and twisted maps. The chart subgroup `points` is the image
of \(U(F)\). Its closedness follows from the closed immersion, which also
identifies \(U(F)\) homeomorphically with this image. Transporting the
given automorphisms across the identification gives the continuous group
automorphisms `adU` required in the chart.

The untwisted product map is a closed embedding. Indeed the inverse
of the multiplication isomorphism gives two continuous coordinate maps
on \(P(F)\), the maps `leviComponent` and `radicalComponent` from
`Langlands.GroupScheme.Rational.LeviRetraction`. The inclusion of \(P(F)\)
is a closed embedding. For the twisted product one first applies `adU 1`
to the radical variable, then takes the untwisted product and translates
on the right by \(z\).

The chart uses Haar measures on the two subgroups. Its positive root at
\(y\) is the square root of `mulEquivHaarChar (adU y)`, so pushforward
of the radical measure scales by the inverse square of the root. For
local constancy let \(B=K\cap U(F)\) in the image coordinates. When
\(t\) is close to \(y\), the element \(i(t)i(y)^{-1}\) lies in \(K\).
The two adjoint images of any radical element differ by conjugation
by this element. Hence the preimages of \(B\) agree. Their common Haar
mass is finite and positive since they are compact open neighborhoods
of the identity. Cancelling it in the two change-of-variables formulas
gives equality of the Haar characters.

This construction derives the chart from the algebraic data. An Iwasawa
factorization and normalization for specified ambient and Levi measures
require separate arguments.
