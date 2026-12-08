# Traces of lifted finite endomorphisms

Let \(U\) be a complex vector space, \(H\) a complex Hilbert space, and \(L\)
a complex-linear map from \(\operatorname{End}_{\mathbb C}(U)\) to the
bounded endomorphisms of \(H\). Given a bounded operator \(A\) on \(H\) such
that \(A L(F)\) is trace class for every \(F\), `liftedOperatorTrace` is
the linear functional \(F\mapsto\operatorname{tr}(A L(F))\).
Suppose \(U\) is finite-dimensional, \(L\) is multiplicative, and \(A\)
commutes with the image of \(L\).
`operatorTrace_mul_endomorphismLift` gives
\[
\operatorname{tr}(A L(F)) =
\operatorname{tr}(F)\operatorname{tr}(A L(q\otimes\ell)),
\qquad \ell(q)=1 .
\]
The proof uses trace cyclicity on a product of two lifted rank-one maps.
Interchanging the factors reduces the rank-one trace to the chosen
idempotent \(q\otimes\ell\). Expansion in a finite basis gives the identity
for every endomorphism.

Let \(j:E \to H\) be a complex-linear isometric embedding of Hilbert spaces,
and assume the trace-class operator \(A\) has range in \(j(E)\).
The bounded operator \(B\) on \(E\) satisfying \(A j = j B\) is trace class
and has the same trace as \(A\) by `operatorTrace_eq_of_isometric_range`.
The proof uses the adjoint of \(j\) and rectangular trace cyclicity.
