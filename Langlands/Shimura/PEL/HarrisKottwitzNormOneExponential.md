# The norm-one component of the Harris similitude exponential

Kottwitz gives the real similitude equation and identifies the real
multiplier kernel with a product of signature unitary groups in
*On the λ-adic representations associated to some simple Shimura
varieties* (1992), Section 1, printed pp. 654–655. The Lie algebra
splitting and the derivative of an extended orbit follow from this
similitude equation.

The real direction \(X\) splits into its component of infinitesimal
multiplier zero and the central direction \((\nu(X)/2)1\), where
\(\nu(X)\) is the infinitesimal multiplier. `normOnePointsExp` takes
the exponential into the actual norm-one group. In
`pointsExp_split_normOne`, the two Lie components commute, so the
matrix coordinate of the exponential factors as the product of their
exponentials. The multiplier of the norm-one component is one. The
positive scalar component is \(\exp(t\nu(X)/2)\), whose multiplier
is its square.

`HarrisNormOneExponentialDerivativeStatement` assumes a derivative
\(s\) at zero of the central character on the positive scalar
exponential. It also assumes a derivative \(y\) at zero of the orbit
of \(x\) along the projected exponential. The proof rewrites the
extended orbit as the product of the scalar character and the
norm-one orbit. The chain rule and the scalar multiplication rule
give the derivative \(y+(\nu(X)s/2)x\) in the ambient normed space.
