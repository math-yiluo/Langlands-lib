# Paying for the discriminant with root gaps

This is the pointwise step in the translated order-zero estimate modeled on
Wallach, *Real Reductive Groups I* (1988), §§7.4.3–5, pp. 244–247. Write
\(n=|P|\), \(D=|D_G(t)|\) and assume all positive root characters at \(t\)
are at distance at least \(\varepsilon>0\) from one. The characters have
modulus one by compactness, so opposite roots have equal gaps. Taking norms
in the root product gives \(D\ge\varepsilon^{2n}\), hence regularity.
The real-root sign has norm one and the denominator has norm \(\sqrt D\).
Thus \(\varepsilon^n\sqrt D\le D\).

Let \(a=1+\sigma(g)\) and \(b=1+\sigma(g^{-1}tg)\). Given a length bound
\(D^p a\le C b\), raising to the natural power \(r\) yields
\(\varepsilon^{2npr}b^{-r}\le C^r a^{-r}\). Apply this to the order-zero
Schwartz bound on \(f(g^{-1}tg)\), keeping the factor \(\Xi(g^{-1}tg)\).

`elliptic_test_majorant` bounds the norm of the invariant integral multiplied
by \(\varepsilon^{n+2npr}\). The norm of the orbital integral is bounded by
the nonnegative quotient integral of the norm. Cartan commutativity identifies
the pullback with the norm of the conjugated test, measurable by continuity.
`lintegral_compact_quotient` then gives the group integral with the reciprocal
Cartan mass. The scalar inequalities above leave the integral of
`ellipticXiKernel` multiplied by that reciprocal mass, \(C^r\), and the single
Schwartz seminorm of exponent \(r\).
