# Twisting functions by a determinant character

`determinantTwist s` multiplies functions on `GL_n(F)` by \(g \mapsto |\det g|_F^s\).
The inverse uses exponent \(-s\). The character is smooth and is trivial on the
unitary compact subgroup, so multiplication commutes with compact translations.
The proof transports the finite-dimensional span of compact translates to get
`determinantTwistKFinite` on the compact-finite parts of function spaces.

The right derivative of a multiplicative function is its value times its right
derivative at the identity. Applying the Leibniz rule gives
`determinantTwist_rightDerivative`, in which the right derivative after the twist
is obtained by adding that scalar to the original derivative before twisting.
`determinantTwistDifferential` extends the scalar complex linearly, giving the
Lie action formula on the complexified Lie algebra.
