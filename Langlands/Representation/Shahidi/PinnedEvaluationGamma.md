# The pair gamma factor for the trivial unramified tuples

Let \(F\) be a \(p\)-adic field with residue cardinality \(q\), let \(\psi\)
have additive conductor zero, and give \(F\) the self-dual additive Haar
measure for \(\psi\). For the normalized unramified principal series in ranks
\(m+1\) and \(n+1\) induced from the tuples with every entry one,
`isPadicSymmetricGammaFactor_trivialUnramifiedSmoothDual` proves the JPSS
gamma relation for the first series paired with the smooth dual of the
second. The rational function `trivialUnramifiedPairGamma` is
\[
  \left(\frac{1-X}{1-q^{-1}/X}\right)^{(m+1)(n+1)}.
\]

The proof uses the smooth-dual equivalence with the principal series of the
inverse tuple, which is again the tuple of ones. Principal-series gamma
multiplicativity applies to the actual inducing representations. Each
rank-one pair has trivial product character. The conductor-zero formula
with self-dual Haar gives epsilon coefficient one and exponent zero.
Both Euler denominators are \(1-X\), with the dual one evaluated at
\(q^{-1}/X\). The two finite products therefore become the displayed power.
The multiplicativity used here is that of Jacquet, Piatetski-Shapiro and
Shalika, *Rankin–Selberg convolutions* (1983), Theorem (3.1), pp. 404–405.

`trivialUnramifiedPairGamma_at_spectralPoint` applies the rational evaluation
lemmas at \(X=q^{-s}\), where \(q^{-1}/X=q^{-(1-s)}\). For
\(\operatorname{Re}(s)>1\), the first argument has norm below one and the
reflected argument has norm above one. The two polynomial values are
nonzero, so the resulting rational value is regular and nonzero there.
