# Pulling back a compact Cartan half sum

`adjointSpinRho` proves `AdjointSpinRhoStatement`. The proof uses the half sum
from the shift in Knapp (1986), Theorem 9.20, printed pp. 310–311. The Clifford
argument and period test here are internal derivations.

## Period test

Exponentiation from a compact Cartan Lie algebra to its subgroup is a continuous
homomorphism by commutativity. It is surjective by `compactCartanExponential`.
The Cartan subgroup is compact by applying the connected case to the identity
component and using its Cartan comparison map. The source is a finite-dimensional
real vector space, so the open mapping theorem for sigma-compact groups makes
this exponential a quotient map. If the complex exponential of a form is trivial
on periods, evaluating it on any chosen logarithm defines a character independent
of that choice. Its pullback is continuous, hence so is the character.

## The sign at a period

Let `X` be an upper period, `Y = X/2`, and `h = exp Y`, so `h² = 1`. The
compatibility of the Cartan exponentials makes `2 e(Y)` a base period.
By `exists_halfPeriod_rank`, the rank of `Ad(p h) − 1` is `2n` and the
exponential of the half sum at `e(X)` is `(-1)^n`.

The polar form of the quadratic form used for the lift is twice the symmetric
nondegenerate regular trace form. The adjoint action preserves this quadratic
form, and `Ad(p h)` is an involution. Applying `reverse_of_even_involution`
to the even Clifford unit `j(h)` gives `reverse(j(h)) = (-1)^n j(h)`. Both
`j(h)²` and `reverse(j(h)) j(h)` equal one, the former by multiplicativity and
the latter by hypothesis. Injectivity of the real scalar map gives `(-1)^n = 1`,
which is precisely the required period test for the pulled back half sum.
