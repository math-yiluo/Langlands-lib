# Proof of simultaneous analytic division

The theorem `weakAnalyticDivision` proves `WeakAnalyticDivisionStatement`.
Assume that `T` is weakly analytic at every point and `U` is weakly analytic at
zero. Assume also that near zero each orbit `T z v` and `U z w` stays in a
finite-dimensional subspace. The scalar `d` is entire and nonzero somewhere,
`e` is analytic at zero, and `U 0` is injective. Finally, near zero the
composite `U z ∘ T z` is `d z * e z` times the identity.

The complex analytic identity theorem makes the order `q` of `d` at zero
finite. Its order factorization defines `d'` at zero and the quotient by
`z ^ q` defines it elsewhere. Order additivity gives a lower bound of `q`
for the order of the composite scalar `d * e`.

`weakTaylorPoleCancellation` gives weak analyticity at zero of the divided
operator, with value the Taylor map of degree `q`. Away from zero each
scalar coordinate is the original coordinate divided by `z ^ q`. The
factorization at zero uses the vanishing of the zeroth Taylor map when
`q > 0`, and its equality with `T 0` when `q = 0`.
