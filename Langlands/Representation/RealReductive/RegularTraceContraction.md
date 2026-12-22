# Contraction by the inverse regular trace form

For a real reductive group let \(B(X,Y)=\operatorname{Tr}(L_{XY})\)
on the real Lie algebra, where \(L\) is left multiplication on the
ambient real algebra. This is `lieAlgebraTraceForm`. Positivity of
\(B(X,X^\dagger)\) for \(X\ne0\) makes \(B\) nondegenerate. We use this
normalization so that restrictions to subalgebras in the same ambient
algebra use the same trace.

Let \(X_i\) be the basis `regularTraceBasis` and \(Y_i\) its trace dual.
For a real bilinear map \(F\) with values in a real vector space,
`traceContraction` is \(\sum_i F(X_i,Y_i)\). It equals
\(\sum_k F(x_k,y_k)\) for any finite families satisfying
\[
     \sum_k B(x_k,Z)y_k=Z
\]
for every \(Z\). Indeed, expand \(x_k\) in the basis \(X_i\),
interchange the sums and use the displayed identity at \(Y_i\).
Symmetry of \(B\) and the two reconstruction formulas give invariance
under transposition. Applying the same criterion after the adjoint
action gives invariance under every group element.

For the infinitesimal identity, expand the sum with first entries
\([Z,X_i]\). Skew-adjointness of \(\operatorname{ad}Z\) for \(B\)
transfers the bracket to the second entry with a minus sign. Thus
\[
 \sum_i\big(F([Z,X_i],Y_i)+F(X_i,[Z,Y_i])\big)=0 .
\]
For a real-linear map \(D\) into an associative real algebra,
`traceCasimirOperator` contracts \(F(X,Y)=D(X)D(Y)\).
When \(D\) takes brackets to commutators, the infinitesimal identity
expands to commutation with \(D(Z)\). These formulas allow the same
contraction to be evaluated in bases adapted to a parabolic and on
different representations.
