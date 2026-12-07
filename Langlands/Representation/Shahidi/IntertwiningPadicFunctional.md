# Algebraic coefficients of Shahidi's p-adic intertwining operator

`ShahidiIntertwiningLinearEvaluationStatement` concerns a section `f` in the
convergence domain of the p-adic operator `shahidiIntertwining`. For any
complex-linear functional `Λ` on the source tensor product, if
\(a\mapsto\Lambda(f(w_{m,n}u'(a)g))\) is integrable, the theorem
`shahidiIntertwining_eval_linear` gives
\[
\Lambda\bigl(\mathrm{flip}^{-1}(A(s)f)(g)\bigr)
=\int \Lambda(f(w_{m,n}u'(a)g))\,d\mu(a).
\]
The two inducing representations are smooth. The measure is a Borel
additive Haar measure satisfying `IsModulusScaling`.

The proof intersects a Levi stabilizer of the inverse-flipped value with
the pullback of a right stabilizer of `f` under conjugation by \(w_{m,n}g\).
It takes a compact open subgroup of this intersection. The determinant
norms of both blocks are one there because each norm character is
continuous and has positive values. For \(l=(l_0,l_1)\) in this subgroup,
the change of variables is \(a\mapsto l_1 a l_0^{-1}\). The norm identities
make its Jacobian and the source covariance scalar equal to one. The
Weyl conjugation identity and right invariance give covariance of
\(a\mapsto f(w_{m,n}u'(a)g)\) under this action. The compact open
exhaustion and `HasIntegral.linear_eq_integral` then give the formula
from `hasIntegral_shahidiIntertwining`.

The operator is the one in F. Shahidi, *Fourier transforms of
intertwining operators and Plancherel measures for GL(n)*, Amer. J. Math.
106 (1984), 67–111, (0.1), p. 72. The coefficient identity supplies the
local evaluation for the block-swap factorization in C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
Sup. (4) 22 (1989), 605–674, §II.1 and Lemma III.1. The argument here is
derived from the Library's smooth weak integral for Shahidi's operator
and compact-group averaging.
