# Taylor subtraction for a truncated Mellin transform

Let the amplitude take values in a complex Banach space. Subtract its first `N`
Taylor terms on `(0, 1]` and extend the remainder by zero. If the remainder is
locally integrable on `(0, ∞)` and bounded on `(0, 1]` by `C t^N`, its Mellin
transform is holomorphic on `Re(s) > -N`. The zero extension gives arbitrary
power decay at infinity. The bound at zero gives the other growth hypothesis
of Mathlib's Mellin differentiability theorem.

Each subtracted monomial contributes its coefficient divided by `s + j` on
`Re(s) > 0`, by `hasMellin_cpow_Ioc`. Multiplication by the product of those
linear factors gives a holomorphic numerator on `Re(s) > -N`. The identity
with the original truncated Mellin transform follows by adding the integrable
remainder and monomials, and cancelling the corresponding factor in each term.
