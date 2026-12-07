# One-variable pole cancellation for weakly analytic operator families

Let \(T(z)\colon V\to W\) and \(U(z)\colon W\to V\) be weakly analytic at zero,
with the values on each fixed input contained near zero in a finite-dimensional
subspace. Suppose \(U(0)\) is injective and \(U(z)T(z)=b(z)\,\mathrm{id}_V\)
near zero, where \(b\) is analytic and vanishes to order at least \(q\).
`WeakTaylorPoleCancellationStatement` states that \(T\) has Taylor coefficient
maps that vanish in degrees below \(q\). Dividing \(T\) by \(z^q\) and assigning
the coefficient of degree \(q\) at zero gives a weakly analytic family with
the shifted Taylor coefficients.

The assertion follows from finite-dimensional Taylor expansion on each
input, the Cauchy product formula in `WeakTaylorComposition`, and division
by a parameter power in `WeakTaylorNormalization`. It is the local
cancellation step in applying an inverse relation to continue an operator
over an open strip.
