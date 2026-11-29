# Smoothness of coefficients on the localized imaginary slice

In Lapid's §8 integral, the wave packet cutoffs have compact support in the
imaginary slice of a holomorphy domain. The predicate
`IsMeromorphicInCoordinatesOn` is formulated through complex linear coordinate
systems on the complex parameter space, not through a chosen topology on it.

`Langlands.Global.MainTermEuclidean.contDiff_mul_comp_imaginaryParameter`
takes a smooth cutoff \(c\) on the real coordinates that vanishes outside a
closed set \(S\), and a coefficient \(f\) that is meromorphic in coordinates
with domain of holomorphy \(D\). The image of \(S\) under the real-linear
imaginary parameter map \(x\mapsto i\,e(x)\) is assumed to lie in \(D\). The
proof chooses one complex linear coordinate system. Holomorphy of \(f\) on
\(D\) in that system gives smoothness of the pullback along the imaginary
parameter map on the open preimage of \(D\), which contains \(S\). At points
outside \(S\), the product \(c\cdot f\) is locally zero since the complement
of \(S\) is open. Hence the product is smooth on all real coordinates, even
though the coefficient is only known to be holomorphic on \(D\).

The coordinate argument is the local form of
`Langlands.Global.contDiff_comp_imaginaryParameter`, which assumes that the
whole imaginary slice lies in the domain of holomorphy. It supplies the
smoothness in the spectral variables used in Lapid, *On Arthur's asymptotic
inner product formula of truncated Eisenstein series* (2011), §8, p. 328.
