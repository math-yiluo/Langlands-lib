# Proof of the universal property of compact enveloping induction

The linear map on the ordinary tensor product sends \(a\otimes e\) to
\(a\,t(e)\) using the lifted enveloping action on \(X\). The proof extends
the compact Lie intertwining identity to the compact enveloping algebra by
induction on generators, sums and products. Thus the map kills the span of
the balancing differences and descends through the quotient.

The two intertwining identities are checked on pure tensors.
`rep_lift_eq` gives covariance of the lifted action under \(K\), and
associativity of the lifted action gives the Lie identity. The unit takes
\(1\otimes e\) to \(t(e)\). For uniqueness, the same enveloping induction
extends the full Lie intertwining identity to the full enveloping algebra.
Every tensor \(a\otimes e\) is the action of \(a\) on \(1\otimes e\), so any
extension has the prescribed value on pure tensors.
