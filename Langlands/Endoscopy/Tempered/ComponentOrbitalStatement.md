# Twisted orbital integrals across a finite index inclusion

`Langlands.Endoscopy.Tempered.ComponentOrbitalStatement` is a measure
comparison used to analyze passage from connected to full matching in
the setting of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
§1.6 pp. 22–23, §1.10 p. 30 and Remark D.2.2 p. 182. The formula
below is derived from disintegration of Haar measure. It separates a
single orbit calculation from the choices of rational representatives,
transfer factors and packet normalizations in those identities.

Let \(e:L\hookrightarrow G\) be a closed embedding of locally compact
Hausdorff groups. Take finite partitions
\[
 G=\coprod_{i\in I} e(L)a_i,\qquad
 D=\coprod_{j\in J} b_j c(C),
\]
where \(C\) and \(D\) are the twisted centralizers of \(\delta\in L\)
and \(e(\delta)\in G\), and \(c\) is induced by \(e\). The twists
are endomorphisms \(\sigma,\theta\) with \(\theta\) continuous and
\(\theta e=e\sigma\). The image of \(L\) is open since the other
finitely many cosets are closed.

Use bi-invariant Haar measure on \(G\), and on \(D\) use a left and
right invariant measure finite on compact sets and positive on opens.
Take the pullbacks to \(L,C\) in the sense of `Measure.comap`. Use
`LeviOrbitMeasure` on each side, in particular quotient measures
compatible with these choices by integration along the left cosets.
Assume the orbit map from \(D\backslash G\) to \(G\) is a closed
embedding. For each Schwartz–Bruhat test \(f\) on \(G\), define
\(f_i(x)=f(a_i^{-1}e(x)\theta(a_i))\). Then the unnormalized
twisted orbital integrals satisfy
\[
 |J|\, O^\theta_{e(\delta)}(f)
   = \sum_{i\in I} O^\sigma_\delta(f_i).
\]
The factor on the left is the centralizer index. Only when the
summands coincide can the right side be replaced directly by \(|I|\)
times any one of them. No action on the rational classes or invariance
of the test under the component group is assumed here.
