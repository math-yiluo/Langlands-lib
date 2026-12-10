# Local detection by smooth norm-one tests

`HarrisNormOneLocalTestDecayStatement` concerns a family \(F_t\) of complex functions
on the Harris norm-one group with a Haar measure \(\mu\). For each smooth compactly
supported test \(f\), it assumes integrability of \(fF_t\) and a bound on
\(\left|\int fF_t\,d\mu\right|\) uniform over \(t\geq 0\). If \(T_j\to+\infty\)
and \(s(t)\to 0\) as \(t\to+\infty\), any joint limit of \(s(T_j)F_{T_j}(y)\)
as \(j\to\infty\) and \(y\to y_0\) is zero.

The proof `harrisNormOneLocalTestDecay` uses
`exists_normOne_smoothBump` to test a purported nonzero limit \(l\).
After multiplying by \(l^{-1}\), joint convergence gives real part greater
than \(1/2\) for all sufficiently large \(j\) and all \(y\) in a fixed
neighborhood of \(y_0\). A nonnegative bump supported there with value \(1\)
at \(y_0\) has strictly positive integral by continuity and the Haar measure
property. The real part of its rescaled pairing is at least half that integral.
The uniform test bound and \(l^{-1}s(T_j)\to 0\) force the pairing to tend to zero.
