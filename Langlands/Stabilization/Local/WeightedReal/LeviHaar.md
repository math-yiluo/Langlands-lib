# The Haar factors of the full Levi and the constant term

`LeviHaarStatement` relates the two pushforward formulas in `FullLeviKernel`
to the choice of measures for normalized descent. The starting convention
is the Iwasawa integration formula of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, I.3.1, p. 56.
The calculation only concerns the measure in this formula.

Let \(G\) be a real reductive group of inner type, \(Z=A_G\) its split
component and \(G^0\) its zero group. Fix a parabolic pair with full Levi
\(M\), nilradical subgroup \(N\), and Levi slice \(L=M\cap G^0\).
Multiplication induces a topological group isomorphism
\[
 e:L\times Z\longrightarrow M,\qquad (l,a)\longmapsto la.
\]
For any Borel Haar measures \(dl,da,dn\) on \(L,Z,N\), the pushforward
\(dm=e_*(dl\,da)\) is Haar on \(M\).

Use probability Haar \(dk\) on the maximal compact subgroup \(K\).
Suppose a measure \(d\mu\) on \(G^0\) and a Haar measure \(dg\) on \(G\)
satisfy the following equalities with positive \(c,r\),
\[
 d\mu=c\,[(l,n,k)\mapsto lnk]_*(dl\,dn\,dk),\qquad
 dg=r\,[(h,a)\mapsto ha]_*(d\mu\,da).
\]
Take an `IwasawaChart` with the given inclusion of \(M\) in \(G\), and
topological group isomorphisms \(n_0,k_0\) from \(N,K\) to the radical
and compact subgroup of the chart preserving the elements of \(G\).
Then
\[
 d\nu=rc\,((n_0)_*dn)\otimes((k_0)_*dk)
\]
satisfies `IsIwasawaMeasure` for \(dg,dm\) and equals the chart's
`radicalMeasure` for those measures. In particular pushing \(dm\,d\nu\)
forward by \((m,u,k)\mapsto muk\) gives \(dg\). This uses that \(a\) is
central, so in \(lnka\) it can be moved next to \(l\) without changing
any of the other coordinates. The conclusion fixes the full Levi measure
from the specified slice and split measures.
