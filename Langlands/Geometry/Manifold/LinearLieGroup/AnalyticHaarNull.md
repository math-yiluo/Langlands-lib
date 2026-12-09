# Haar measure of analytic zero sets in linear Lie groups

`IsExpLieAlgebra.ae_ne_zero_of_analytic` gives an almost-everywhere nonvanishing
criterion for the restriction of an ambient real analytic function to a linear
Lie group. The hypothesis asks for a point where the function is nonzero in
each connected component.

The exponential generation of the identity component produces a curve from
the identity to any element in that component. A finite product of curves
`t ↦ exp(tX)` is analytic in the ambient algebra, as is its inverse. Right
translation then gives such a curve from any element of the group to a
nonzero point in its component.

For each starting point, choose a curve whose endpoint has nonzero value.
The endpoint stays nonzero for starting points in an open neighborhood. For
each point there, the function along the curve is a one-variable real
analytic function with a nonzero value, so its zero set has Lebesgue measure
zero by the isolated-zero theorem. Fubini gives a parameter arbitrarily
close to zero for which the corresponding left translate of the
neighborhood has Haar-null zero set. The translated neighborhood contains
the given starting point. Local nullity gives global nullity in the
second-countable group.
