# Testing regular Arthur sections with an algebraic functional

`ArthurAveragingStatement` is a criterion for comparing section values
when a map on inducing vectors need not preserve smooth duals. One example
is evaluation of an inner induced function in a comparison of induction
in stages. The criterion is derived from the compact averaging argument
for the smooth dual and the integral identity of `ArthurSection.Regular`.

Let $C$ be an Arthur section for a pair of parabolics with common Levi
$M$. The condition `C.Stable` requires an s-finite quotient measure and a
cofinal system of compact open subgroups $L$ of $M$ with `C.Average L`.
Such an average consists of a right invariant Borel probability on $L$
and the conjugation map $([u],k)\mapsto[kuk^{-1}]$ on the quotient. The
map must take the product of the quotient measure and this probability to
the quotient measure.

For a smooth inducing representation and a regular family, `C.Tested`
then gives a meromorphic scalar function for each input section, point
and algebraic linear functional on the inducing space. The function is
analytic at zero with the prescribed value of the operator there. At any
point in the convergence region where the twisted scalar integrand
descends to an integrable function, the continuation agrees with its
integral multiplied by the normalizing factor. The statement makes no
integrability assertion for a general algebraic functional.
