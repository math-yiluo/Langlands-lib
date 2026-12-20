# Local comparison of Haar measures in exponential coordinates

`Langlands.Endoscopy.Tempered.ExponentialHaarStatement` uses a chart \(e\)
from a Banach space \(Y\) over an ultrametric field of characteristic zero
to a topological group \(G\), sending zero to one. It assumes that \(Y\)
has a compact open additive subgroup and that on the chart source
\(\rho(e(x))=\exp(i(x))\), for a monoid homomorphism \(\rho\) into a
Banach algebra and a continuous linear embedding \(i\).

Give \(Y\) an additive Haar measure \(\nu\) and \(G\) a two-sided Haar
measure \(\mu\). There is a positive scalar \(c\) and a neighborhood \(V\)
of zero in the chart source such that every compact open \(U\subseteq V\)
and every \(a\in G\) satisfy the real volume identities

\[
 (c\mu)(e(U))=\nu(U)=(c\mu)(a\,e(U)\,a^{-1}).
\]

This local normalization lemma is derived for the compact subgroup
calculation in `WhittakerFiltrationStatement`, motivated by the regular
coefficient comparison of AGIKMS, Appendix D.4 and the exponential
subgroups of Varma, Lemmas 5–6. It allows the additive measure to be chosen
first. The scale \(c\) accounts for the initial choice of group measure.
