# The corrected star on regular block powers

`KPRegularBlockStarStatement` states the block identity for `kpTwistedStarMap`
in the Steinberg family with parameter zero and determinant twist `c`. The
field is a characteristic-zero nonarchimedean local field containing a
primitive `n`-th root, with `n` positive. The pairing `H` may be the Hilbert
pairing or its inverse. Each Steinberg kernel is central and its coefficient
map takes the defects to the inverse pairing.

For a nonempty block shape and a block tuple whose embedded matrix has
regular semisimple `n`-th power, the first coordinate of the corrected star
of the embedded tuple equals the product of those of the individual stars.
The second coordinate is the embedded tuple of powers by
`projection_kpTwistedStarMap`. The assertion concerns actual lifts. It
involves no representation or choice of local splitting.

This is the algebraic compatibility needed to factor the star ratios in
`IsKPCharacterLift`. Its origin is the block cocycle formula with trivial
cochain (`kpHilbertFamilyBlockMapData_cochain`) together with the sign
formula in `MetaplecticStarMap`. In the power of a section the cross terms
have exponent `n.choose 2`, so only even degree requires a sign comparison.
The determinant correction removes the contribution of the determinant
twist. For even degree one expects the cross terms of `kpStarSign` to
cancel the remaining quadratic symbols of the block determinants. For two
eigenvalues from different blocks the relevant quadratic symbol identity is
\((-xy,x+y)=(x,y)\). It follows by expanding the Steinberg relation for
\(x/(x+y)\) and \(y/(x+y)\). Regularity of the even power excludes opposite
eigenvalues. Applying this identity over the factors of the tensor product
of the two eigenvalue fields and using the norm projection formula explains
the determinant symbols. This file states the comparison without proving it.
