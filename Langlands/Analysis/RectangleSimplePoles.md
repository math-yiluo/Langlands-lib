# The rectangle formula for a finite set of simple poles

For a holomorphic numerator `g` divided by the product of the distinct factors
`s - p`, the residue at `p` is `g p` divided by the other factors evaluated
at `p`. The rectangle boundary integral is `2πi` times the sum of these
coefficients when all poles lie strictly inside the rectangle.

The proof subtracts an interpolation polynomial from `g`. Each summand of that
polynomial is a residue coefficient times the product of the factors other than
the pole it indexes. At that pole the summand supplies `g p`, and all other
summands vanish. The difference divides holomorphically by the full product.
The proof performs this division one factor at a time with the divided slope
and preserves the remaining zeros since the poles are distinct.

On the edges the original quotient equals the holomorphic remainder plus the
sum of the reciprocal kernels multiplied by the residue coefficients.
Interval integral linearity makes the same decomposition for the oriented
boundary integral. The holomorphic part integrates to zero, and each reciprocal
kernel contributes `2πi` by `rectangleBoundaryIntegral_inv_sub`.

Mœglin–Waldspurger move one integration coordinate across finitely many
simple poles in §III.6, p. 660 (PDF p. 57), formula (3) of
*Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22 (1989), 605–674.
`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
