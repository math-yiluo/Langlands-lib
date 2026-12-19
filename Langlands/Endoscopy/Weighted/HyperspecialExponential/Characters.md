# Rational characters of an exponential pair

`IntegralExponential.mem_normKernel` shows that the group element of a
topologically nilpotent exponential pair belongs to the common norm kernel
of rational characters. This is the character condition for the integral
point criterion in `Langlands.Endoscopy.Weighted.HyperspecialExponential.Group`.

For a character \(\chi\), the scalar matrix with entry \(\chi\) defines a
one-dimensional representation by naturality on test schemes. In positive
Lie dimension the dimension bound implies \(e+1<p\), so the matrix
criterion applies. The topologically nilpotent differential is integral
in dimension one. Hence both \(\chi(g)\) and \(\chi(g^{-1})\) are integral.
In Lie dimension zero the tangent is zero, so the graph identity itself
gives the identity matrix. In both cases the two orders are nonnegative
and sum to zero. This gives the required vanishing of the character
valuation.
