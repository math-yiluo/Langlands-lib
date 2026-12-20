# Factorization and translation on small exponential lattices

`Langlands.Endoscopy.Tempered.ExponentialFactorStatement` concerns a chart
\(e\) from a Banach space \(Y\) over an ultrametric field \(F\) of
characteristic zero to a topological group \(G\). It sends zero to one.
Suppose that a monoid homomorphism \(\rho\) into a Banach algebra and a
continuous linear embedding \(i\) into that algebra satisfy
\(\rho(e(x))=\exp(i(x))\) on the chart source.

Let \(L\) be a compact open additive subgroup of \(Y\) and \(q\) a
continuous linear projection preserving \(L\). There is a neighborhood
\(V\) of zero in the source with the following properties for every
\(B=tL\) contained in \(V\), where \(t\in F^\times\).

* For \(x\in V\), the set \(x+B\) lies in the source and
  \(e(x+B)=e(x)e(B)\).
* For \(x\in B\), one can write \(e(x)=e(r)e(s)\) with
  \(r,s\in B\), \(q(r)=r\) and \(q(s)=0\).

This is a local analytic lemma motivated by the ordered decomposition of
compact subgroups used in the Whittaker approximation in Varma, *On a
result of Mœglin and Waldspurger in residual characteristic 2*, Lemmas 5–6,
and by the regular coefficient comparison in AGIKMS, Appendix D.4.
The projection can separate positive and nonpositive directions. Identifying
its two exponential images with the appropriate subgroups and fixing a
normalization of Haar measure are separate steps.
