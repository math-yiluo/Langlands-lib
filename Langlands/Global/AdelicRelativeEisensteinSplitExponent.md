# The split-central exponent of a continued relative Eisenstein series

In the Levi application of Lapid's Proposition 5, printed pp. 323–324,
the relative series from \(P\) to \(Q\) has split-central exponent
\((\rho_P+\lambda)|_{\mathfrak a_Q}\). The Lean parameter is
`nestedSplitParameter` applied to the inducing half modulus plus the
spectral parameter. This restriction is expressed as a character parameter
of \(Q\).

A point of the positive split component of \(Q\) has a lift to that of
\(P\). The covariance of the inducing form and the Iwasawa height give
the character factor on the twisted inducing function. Relative
summation intertwines this action. The resulting identity extends from a
regular chamber to the supplied holomorphy domain by meromorphic
uniqueness in intrinsic coordinates.

The positive split component detects all character parameters of \(Q\)
by `eisensteinPositiveParameters`. Evaluation at a point where the
continued series is nonzero therefore proves uniqueness of its exponent.
