# Reduced norm in a local similitude exponential chart

For \(k \subset F \subset E\), a central simple \(E\)-algebra \(B\), and a
coefficient field \(R\) over \(k\), the restricted norm-multiplier map takes
its reduced norm in \(E \otimes_F (F \otimes_k R)\). Composing the two
coefficient identifications in `UnitaryPoints.tensorEquiv` gives the
appropriate chart on \(R \otimes_k B\).
`restrictedReducedTrace` is the extended reduced trace in these same
coefficients. On \(r \otimes x\) it has value
\(\operatorname{Trd}_{B/E}(x) \otimes (1 \otimes r)\).

Over an ultrametric \(R\) with a nonzero natural number of norm less
than one, the restricted norm coordinate of a small exponential equals
one exactly when this trace vanishes. The proof uses left regular
norms on both coefficient algebras and transports exponentiation along
the continuous tensor chart. `reducedNorm_exp_eventually` gives the
exponential of the extended trace. The local exponential chart in the
center is injective near zero and detects whether that trace is zero.
