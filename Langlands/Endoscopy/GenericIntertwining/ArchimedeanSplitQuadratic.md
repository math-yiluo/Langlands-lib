# Variation of the split quadratic scalar

Let \(B\) be the regular trace form on the split component of a
parabolic \(P\). Take the basis \(X_i\) supplied by `Module.finBasis`
and the family \(Y_i\) obtained by taking trace duals of its coordinate
functionals. The reconstruction formulas `sum_splitCasimirBasis` and
`sum_splitCasimirDual` express \(H\) as \(\sum B(Y_i,H)X_i\) and
\(\sum B(H,X_i)Y_i\). The first is the ordinary coordinate expansion.
The second follows by pairing with an arbitrary vector and using the
first, since \(B\) is positive definite on the split part.

For the half-sum of positive roots \(\rho\), with multiplicities,
`splitCasimirScalar` is the quadratic polynomial
\[
  q_P(\nu)=\sum_i(\nu(X_i)-\rho(X_i))(\nu(Y_i)+\rho(Y_i)).
\]
Its form is motivated by the split product with normalized exponent
\(\nu+\rho\) and a correction of \(-2\rho\) on the first factor.
The calculation here concerns the scalar polynomial itself.

Write \(\eta_H=B(H,\cdot)\), viewed as a complex parameter.
After expanding the products, the two reconstruction formulas give
\[
  q_P(\nu+\eta_H)-q_P(\nu-\eta_H)=4\nu(H).
\]
The terms involving \(\rho\) cancel. The conjugation identity for a
Weyl lift and invariance of the trace form imply \(w\eta_{wH}=\eta_H\),
where \(wH\) means `w.split H` and the action on parameters is pullback.
Thus the entire function `splitScalarDifference`
\[
  f(\nu)=q_Q(w\nu-c)-q_P(\nu+\delta)
\]
satisfies \(f(\eta_{wH})-f(-\eta_{wH})=-4(c(H)+\delta(wH))\).
It is nonconstant whenever the two weights differ in this test,
in particular under the weight inequality in `IsHighestMoment`.
