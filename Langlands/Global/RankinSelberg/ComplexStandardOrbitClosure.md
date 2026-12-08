# Group invariance of closed standard-module images

The submodule `complexStandardUnderlyingRange R p` is the norm closure of
the image of \(p\) in the underlying normed carrier of \(R\). The theorem
`complexStandard_rangeClosure_invariant` shows that this closure is
\(\mathrm{GL}_n(\mathbb C)\)-invariant when \(p\) intertwines the real
Lie derivatives on the compact-finite complex standard module with the
genuine derivatives of \(R\).

If a translate of an image vector is outside the closure, its class in
the normed quotient is nonzero. Hahn–Banach yields a continuous scalar
functional on the quotient that detects the class. Composing with
the quotient map gives a family of smooth scalar orbit coefficients.
The chain rule and the Lie intertwining hypothesis show that right
differentiation of this family acts through the standard real Lie
generators. The coefficients are analytic in the invertible matrix chart
by `ComplexLocalIntertwinerAnalytic`. They vanish at the identity on the
whole standard module, so `ComplexLocalIntertwinerEvaluation` identifies
the family with zero on the connected group. This rules out the
nonzero quotient class. Continuity of each fixed group operator gives
invariance on the norm closure.
