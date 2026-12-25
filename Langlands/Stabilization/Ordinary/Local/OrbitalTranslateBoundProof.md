# Proof of the local translation bound

`Langlands.Stabilization.Ordinary.Local.orbitalTranslateBound` proves
`Langlands.Stabilization.Ordinary.Local.OrbitalTranslateBoundStatement`
(module `Langlands.Stabilization.Ordinary.Local.OrbitalTranslateBound`).
The first conjunct is the private lemma `finite_majorant`; the second
follows from it by dominated convergence.

## The finite majorant

Fix a component \(i\) and a test \(f\), and use the topological group
structure on the points supplied by the measures. The definition of the
tests (`LocalTestData.componentTests`) gives a compact set \(K\) such
that every \(x\) with \(f_i(x)\ne0\) has a central translate
\(\mathrm{embed}_i(a)\,x\) in \(K\).

At each point \(y\in K\) the nonvanishing hypothesis gives a test \(g\)
with \(g_i(y)\ne0\). Scaling it so that its value at \(y\) is
\(|f_i(y)|+1\), we get \(y\in U_g=\{x:|f_i(x)|<|g_i(x)|\}\), which is
open by the continuity hypothesis. A finite subcover gives a finite set
\(S\) of tests, and \(B=\sum_{g\in S}|g_i|\) is continuous with
\(|f_i(y)|<B(y)\) on \(K\). The set of pairs \((z,y)\) with
\(|f_i(y)|<B(z^{-1}y)\) is open and contains \((1,y)\) for \(y\in K\).
By compactness of \(K\)
(`IsCompact.eventually_forall_of_forall_eventually`) there is a single
neighborhood of \(1\) such that \(|f_i(y)|<B(z^{-1}y)\) for all \(z\) in
it and all \(y\in K\).

Now let \(z\) be in this neighborhood and \(x\) arbitrary. If
\(f_i(zx)=0\) the bound holds since \(B\ge0\). Otherwise choose \(a\) with
\(y=\mathrm{embed}_i(a)\,zx\in K\). Centrality gives
\(z^{-1}y=\mathrm{embed}_i(a)\,x\). The equivariance
`LocalTestData.eval_central` multiplies both \(f_i\) at \(y\) and every
\(g_i\) at \(z^{-1}y\) by the same value \(\chi(a)^{-1}\), so the
inequality at \(y\) reads
\(|\chi(a)^{-1}|\,|f_i(zx)|<|\chi(a)^{-1}|\,B(x)\). Cancelling the
nonnegative factor gives \(|f_i(zx)|\le B(x)\).

## Continuity of the translated integrals

Assume convergence, fix \(i\), a strongly regular \(a\) and \(f\), and take
\(S\) from the majorant. The function
\(q\mapsto\sum_{g\in S}|\mathrm{restrictOrbit}_{i,a}(g)(q)|\) on the
quotient \(H_{i,a}\backslash H_i\) is integrable for the quotient measure,
as a finite sum of norms of integrable functions. For \(z\) near \(1\) it
dominates the translated integrand
\(q=[x]\mapsto f_i(zx^{-1}ax)\), by the majorant at the point
\(x^{-1}ax\). Each translated integrand is continuous on the quotient,
because its pullback along the open quotient map
(`leftQuotient_isOpenQuotientMap`) is continuous; hence it is
almost everywhere strongly measurable. For each fixed \(q\) the integrand
is continuous in \(z\). `MeasureTheory.continuousAt_of_dominated` gives
continuity of the integral at \(z=1\).
