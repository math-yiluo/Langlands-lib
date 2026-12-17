# Extending an affine group point from a localization

These coordinate lemmas connect the divisibility argument of
`CameralWallDescent` with actual scheme-valued points. They apply to any
affine group scheme over an affine base.

For a point \(x\) over \(T=A[1/d]\) and any coordinate \(c\), write
\(c(x)d^n=a\) in \(T\). Suppose a change of coefficients \(A\to B\)
allows \(x\) to extend to a point \(y\) over \(B\). In the common ring
where the two points are compared, naturality of `Lie.pointCoordinates`
gives \(c(y)d^n=a\). If \(B\) injects into that ring, the equality holds
in \(B\). `numerator` gives the resulting divisibility, allowing any
commuting square of algebra maps with that injectivity property.

`lift_away` assumes that for every such expression the numerator is
divisible by \(d^n\) in \(A\). Cancel the unit \(d^n\) in \(T\) to see that
all coordinates lie in the image of \(A\). If \(A\to T\) is injective,
restricting the coordinate map to this image gives an algebra map into
\(A\), hence a point lifting \(x\). `affineMap_inj` gives uniqueness.
`away_injective` supplies the needed injectivity for a flat algebra over
a domain when the denominator comes from a nonzero element of the domain.
