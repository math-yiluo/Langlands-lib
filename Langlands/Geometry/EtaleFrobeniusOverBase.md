# Frobenius with coefficients pulled back from a base scheme

Let \(f:Y\to X\) be a morphism of schemes of characteristic \(p\),
and let \(a\) and \(b\) be the same power of absolute Frobenius on
\(X\) and \(Y\). If \(F:Y\to Y\) satisfies \(fF=af\), the map
`frobeniusFromBaseCoefficient` on a sheaf pulled back along \(f\)
uses this square and the absolute Frobenius identification on \(X\).

Suppose \(F=bg\) for a map \(g:Y\to Y\) over \(X\).
Naturality of the absolute Frobenius identification and pasting
of inverse-image comparisons identify this coefficient map with
successive pullback along \(b\) and \(g\) with their canonical
coefficient maps. Absolute Frobenius with its canonical map
acts as the identity on étale cohomology. The resulting operator
is therefore cohomological pullback along \(g\).
