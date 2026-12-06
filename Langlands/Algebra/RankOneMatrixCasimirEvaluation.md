# Evaluation of the rank-one Casimir on left-covariant vectors

Let \(R\) act on \(V\) by the matrix enveloping algebra and let
\(\varepsilon\) be a linear map out of \(V\). For \(H\) the split generator
and \(L\) the element `leviTraceSquare`, assume
\(\varepsilon R(N)=0\) for each positive root vector \(N\),
\(\varepsilon R(H)=x\varepsilon\) and
\(\varepsilon R(L)=\lambda\varepsilon\).
These equations model evaluation at the identity of an induced function
whose left action is trivial on the unipotent radical, scalar \(x\) on
the split generator, and scalar \(\lambda\) on the Levi element.

The theorem `traceSquare_eval_of_covariance` applies
`rankOneMatrixCasimirProjection` to the linear map \(u\mapsto\varepsilon R(u)\).
Since \(\varepsilon R(uv)=(\varepsilon R(u))R(v)\), every mixed
product vanishes under the positive-root hypothesis. Applying the split
equivariance twice gives \(\varepsilon R(H^2)=x^2\varepsilon\).
The resulting scalar on the evaluation of the trace Casimir is
\(\tfrac12x^2-(n-1)x+\lambda\).

For \(x=h+it\), `imaginaryTraceSquarePolynomial` writes this scalar as
\[
-\tfrac12t^2+i(h-(n-1))t+\tfrac12 h^2-(n-1)h+\lambda .
\]
The evaluation formula follows by expansion using \(i^2=-1\).
The quadratic term has nonzero coefficient, and the sum of the lower
terms has degree at most one. For normalized induction with \(h=n-1\),
the linear term vanishes.

`rankOneMatrixCasimirEvaluation` compares the displayed evaluation formula
with any scalar action \(R(\operatorname{traceSquare} n)=c\,1\).
Both products give a scalar times the same nonzero linear map
\(\varepsilon\). Cancelling that map shows that \(c\) equals the value of
the polynomial.
