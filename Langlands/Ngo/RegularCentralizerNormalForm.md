# A normal form for regular geometric Lie elements

`Langlands.Ngo.RegularCentralizerNormalFormStatement` is an auxiliary
formulation of the Jordan reduction used in Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, §2.3, p. 32. It chooses coordinates
relative to a fixed split pinning for use with the positive Borel.

Let \(k\) be algebraically closed and let \(p\) be a split pinning of \(G\)
with `GoodCharacteristic k p.base`. Suppose \(X\) has a scheme-theoretic
centralizer of dimension the rank of the full character lattice of the
pinned torus. Then there exist \(v\in G(k)\), \(t\) in the Lie algebra of
that torus and a subset \(S\) of the simple roots such that
\[
 n=\sum_{\alpha\in S}e_\alpha,\qquad [t,n]=0,\qquad
 X=\operatorname{Ad}(v)(t+n).
\]
Here the \(e_\alpha\) are the root vectors of the pinning. The statement
also supplies a group scheme representing the centralizer of \(t+n\),
with the same dimension. This allows the Borel containment lemma to be
applied directly to that representative. No uniqueness of the coordinates
or characterization of \(S\) is required. In particular the empty sum
is allowed and the toral summand retains the central directions.
