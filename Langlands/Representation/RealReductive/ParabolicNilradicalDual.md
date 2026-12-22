# Opposite nilradical duals and their bracket sum

Let \(B\) be the regular trace form on the real Lie algebra and
\(\mathfrak n\) the positive nilradical of a parabolic. The pairing
\((X,Y)\mapsto B(X^\dagger,Y)\) on \(\mathfrak n\) is nondegenerate
by positivity. Apply its inverse to the coordinate functionals of
`nilTraceBasis` and take daggers of the resulting vectors. Together
with the original basis this gives `nilCasimirVector` \(X_i\) and
`oppCasimirVector` \(Y_i\). Their reconstruction formulas are
\[
 \sum_i B(Y_i,X)X_i=X,\qquad \sum_i B(X_i,Y)Y_i=Y
\]
for \(X\in\mathfrak n\) and \(Y\in\mathfrak n^\dagger\). The proof
uses the coordinate formula for the first identity and tests the
second against every element of the positive nilradical.

The correction when ordering the two factors of a quadratic product
is `nilCasimirBracket`, the sum \(K=\sum_i[X_i,Y_i]\).
The regular split element \(H\) preserves both spaces under the bracket.
Expanding \([H,K]\) by the derivation rule and the two reconstruction
formulas gives two double sums. After interchanging indices, the sums
cancel by skew-adjointness of \(\operatorname{ad}H\). Regularity now
places \(K\) in the Levi Lie algebra.

For \(L\) in this Levi algebra, invariance gives
\[
 B(K,L)=\sum_i B(Y_i,[L,X_i])
       =\operatorname{Tr}(\operatorname{ad}L|_{\mathfrak n})
       =2\rho(\operatorname{pr}_{\mathfrak a}L).
\]
The middle equality uses the diagonal entries of the matrix in
`nilTraceBasis`. The last equality is `leviNilradicalTrace_eq` from
`ParabolicNilradicalTrace`.
