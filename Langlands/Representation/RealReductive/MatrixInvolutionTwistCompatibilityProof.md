# Compatibility of the involution with the compact pair

The exponential in the matrix realization takes values `expUnit 𝔸 X`.
Applying the group twist replaces its value in the algebra by
\(\exp(-\sigma X)\), using the formula for the inverse of `expUnit` and
`involution_apply_exp`. Checking this identity on \(tX\) gives membership of
\(-\sigma X\) in the real Lie algebra. The proof uses reversal of products to
show that the negative of the algebra involution preserves commutators, and
then extends the resulting Lie map to complex scalars.

The two involutions commute on units, so the group twist preserves the fixed
subgroup of `R.cartanUnits`. Commutation with \(\dagger\) also preserves the
\(\dagger\)-skew subalgebra, whose complex span is `R.kAlgebra`. The adjoint
identity follows by applying the involution to the formula for conjugation by
a unit and extending the resulting equality to the complexified Lie algebra.
These are the identities underlying the action on relative cohomology used by
Clozel. [Clozel 1991, §3.2, pp. 109–110](https://www.numdam.org/articles/10.1007/BF02699257/)
