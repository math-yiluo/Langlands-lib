# Orbital matching under square dilation

`Langlands.Endoscopy.Tempered.orbitMatching` proves
`OrbitMatchingStatement`. For a fixed pair of matching Lie algebra tests,
the prescribed group tests eventually match. The key is that the weighted
orbital sums on both sides acquire the same factor, even when the regular
orbit dimensions differ.

The calculation isolates the change of tests in the comparison of regular
germs in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.3,
pp. 183–185, and D.4, pp. 188–189 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The precise criterion here follows from the chart, weight and local
matching hypotheses in `OrbitMatchingStatement`.

## One orbit

Write \(q=\operatorname{dilationRadius}(t)\) for the Haar modulus of the
field unit \(t\), viewed in \(\mathbb C\). On a space of dimension \(N\),
`regularDilation` sends \(\phi\) to
\[
 R_{d,t}\phi(y)=a\,\phi((t^2)^{-1}\cdot y),\qquad
 a=\frac{q^d}{(q^2)^N}.
\]
Suppose `InChart` relates this test to \(f\) in the chart \(e\). Take an
`OrbitTerm` at \(x\) and a `GroupClass` with representative \(\gamma\)
satisfying `InChartAt`. The centralizer of \(\gamma\) is the stabilizer
\(G_x\), so the two integrands live on the same left quotient
\(G_x\backslash G\).

The proof of `term_eq` chooses a representative \(g\) of an arbitrary coset.
Set \(y=t^2\cdot(g^{-1}\cdot x)\) and \(u=g^{-1}\gamma g\). If \(y\) lies
in the source, `InChartAt` gives \(e(y)=u\) and `InChart` gives
\(f(u)=R_{d,t}\phi(y)\). Otherwise \(u\) lies outside the target, so both
tests vanish at the indicated points by their support conditions. Thus in
both cases
\[
 f(g^{-1}\gamma g)=R_{d,t}\phi(y)=a\,\phi(g^{-1}\cdot x).
\]
Both integrals use the term's quotient measure. Pulling \(a\) out of the
integral gives the unweighted comparison.

## The common factor and local detection

For a term of weight \(w\) and unweighted Lie algebra integral \(I\),
`InChartAt` prescribes group weight \(q^d w\). Positivity of the Haar
modulus gives \(q\ne 0\). With \(N=d+r\), the lemma `factor` gives
\[
 (q^d w)(aI)=\frac{q^{2d}}{(q^2)^{d+r}}wI=((q^2)^r)^{-1}wI.
\]
`OrbitRow.groupValue_eq` sums this equality over the finite row, including
the empty case. On the second side \(N'=d'+r\) gives the same factor at
the same scale \(t\).

Fix the identity neighborhoods \(U,V\) supplied by `OrbitalNeighborhoods`.
For \(\phi,\psi\) satisfying `LieMatches`, intersect the two eventual
conditions on \(X_n\phi\) and \(X'_n\psi\). At every resulting index \(n\),
the supports lie in \(U,V\) and both chart identities hold. For every row
index and every pair of class families satisfying `InChartAt` at \(t_n\),
the common factor times the equal Lie algebra sums gives equal group sums.
Local detection now gives \(M(X_n\phi,X'_n\psi)\). The threshold may depend
on the test pair. The argument uses the supplied eventual conditions
directly and requires no separate limit assumption on \(t_n\).
