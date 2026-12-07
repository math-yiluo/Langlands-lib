# Entire cancellation of hyperplane factors at a point

Let \(X\) be a finite-dimensional complex normed space, let \(s \in X\),
and let \(d,f,g\) be entire scalar functions on \(X\), with \(d(s) \ne 0\).
Let \(h\) be the product of \(\ell(x)-\ell(s)\) for a finite list of nonzero
continuous complex-linear forms \(\ell\), allowing repetitions.
`exists_entire_division_hyperplaneProduct` proves that if \(df=hg\) on
\(X\), there is an entire \(q\) on \(X\) satisfying \(hq=f\).

On the first hyperplane, the restriction of \(d\) is nonzero at \(s\).
The identity theorem and the cleared identity imply that \(f\) vanishes
on that hyperplane. Holomorphic division gives an entire quotient by the
first form. The cleared identity can then be cancelled away from the first
hyperplane and extended across it by continuity of the entire functions,
including \(g\). This supplies the cleared identity for the remaining list
of factors and allows repeated hyperplanes.

`exists_entire_pow_factor` removes the full order of vanishing at one point
of a nonzero entire function of one variable. The factorization near the
point is given by the analytic order. Away from the point the entire
factor is the ordinary quotient by that power. The local factorization
identifies the resulting function with the analytic factor near the point.

`exists_hyperplaneProduct_factor_of_finset_prod` applies this one-variable
factorization to each affine parameter of the denominator. It collects
the powers of the nonconstant forms into one product, with multiplicities.
A constant form contributes an everywhere nonzero constant because the
original product is nonzero at some parameter.
