# Simple poles from a denominator for the unnormalized operator

`DiscretePairUnnormalizedLClearingStatement` asserts a local denominator bound
for the self-dual unnormalized transposition of two irreducible unitarizable
square-integrable blocks. At a point \(s\), it asks for a rational presentation
with denominator \(L(q^{-z})D\), where \(L\) is the Rankin–Selberg polynomial
of the first block against the smooth dual of the second, \(z\) is the difference
of the two variable parameters, and \(D\) is regular and nonzero at \(s\).

`discretePairSimplePoleFromUnnormalized` proves that this bound implies
`DiscretePairSimplePoleStatement`, the simplicity assertion in
Mœglin–Waldspurger, §I.4 (i), printed pp. 611–612. The denominator hypothesis
allows the proof to use the normalizing quotient of §I.1 (1), printed p. 607,
directly on the unnormalized transposition. [Mœglin–Waldspurger](https://www.numdam.org/articles/10.24033/asens.1595/)

The Lean proof chooses the certified polynomial and epsilon monomial of the
unique inversion. It uses the centered segment data to show that the
polynomial has only simple roots. Scaling the unnormalized presentation by
the normalizing quotient supplies the required presentation \(P\).

Write \(x=q^{-(1+z)}\) and \(x_0=q^{-(1+z_0)}\), where \(z_0\) is the
parameter difference at \(s\). If \(L(x_0)=0\), the proof factors
\(L(X)=(X-x_0)R(X)\) with \(R(x_0)\ne 0\). The multiplier in the pole
statement is \(1-x/x_0=-x_0^{-1}(x-x_0)\). For \(Q\), the proof uses
denominator \(R(x)D\) and scales the unnormalized numerator by the epsilon
monomial and \(-x_0^{-1}\). If \(L(x_0)\ne 0\), it uses denominator
\(L(x)D\) and scales the numerator by the epsilon monomial and \(1-x/x_0\).
In both cases the denominator of \(Q\) is nonzero at \(s\). The factorization
of the original denominator and the one-inversion normalization give the
required identity between \(P\) and \(Q\) for all parameters, with
denominators cleared.
