# Local product coordinates for the lifted compact projection

`coverCompactOneParameterProduct` multiplies, in order, the values
of a finite list of lifted compact one-parameter subgroups at the
given real coordinates. Zero coordinates give the group identity.

For a minimal parabolic pair, `exists_coverCompactCoordinate_localProduct`
chooses the compact Lie directions once. For every point \(g_0\) in the cover,
it then gives a coordinate function \(q\) on the base that is smooth at
\(p(g_0)\), with \(q(p(g_0))=0\). Near \(g_0\), the lifted compact coordinate
at \(g\) is the lifted compact coordinate at \(g_0\) multiplied on the right
by the product at \(q(p(g))\).

The proof applies the product coordinates of the second kind from
`ProductCoordinates` to the ratio of the two compact factors on the base.
The projected compact coordinate in `CoverIwasawa` is smooth in the base
exponential charts. The product in the cover projects to that same ratio,
and both lifted points tend to the identity. Local injectivity of the
covering identifies them. This is the local coordinate calculation for
testing the opposite-chart translates in Bernstein–Krötz, [*Smooth Fréchet
globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684),
§12.1.4.
