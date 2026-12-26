# Transporters throughout a matrix exponential chart

`Langlands.Endoscopy.Tempered.ExponentialTransportStatement` concerns
square matrices on a finite index set over a proper nontrivially normed
ultrametric field \(F\) of characteristic zero. The first assertion is
injectivity of the power series exponential on the set of matrices for
which its value is a unit. For a nonzero matrix algebra this condition
excludes divergent series, since `NormedSpace.exp` uses an infinite sum
whose value in that case is zero. The empty index set is allowed.

Let \(G\) be a group acting on \(X\), both spaces endowed with topologies.
Let \(i\) be an injection of \(X\) into these matrices and \(\rho\) an
injective monoid homomorphism from \(G\) into the same matrices. Suppose
\[
  i(j\cdot v)=\rho(j)i(v)\rho(j^{-1})
\]
and let \(e\) be an open partial homeomorphism from \(X\) to \(G\) with
\(\rho(e(v))=\exp(i(v))\) on its source. Then `Generic.ConjugacyChart e`
holds. For any two points \(v,w\) in the source and every \(j\in G\),
\[
  j^{-1}e(v)j=e(w) \quad\Longleftrightarrow\quad j^{-1}\cdot v=w .
\]
In particular the stabilizer at \(v\) is the centralizer of \(e(v)\).
There is no restriction on the size of \(j\) or requirement that it
preserve the source of \(e\).

This is a derived ingredient in passing between the group tests and Lie
algebra tests used with the local character expansion in AGIKMS,
Appendix D.4, pp. 188–189. The transporter criterion in
`ChartTransferStatement` permits one to use a single representative
from each orbit when comparing the two orbital integrals. The criterion
alone makes no assertion about quotient measures or transfer factors.
