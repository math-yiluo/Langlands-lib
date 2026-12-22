# Finite étale sections are locally constant

Source: Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §4.8, p. 69, Lemma 4.8.4, as used in
§§4.9.1–4.9.3.

`LocallyConstantSectionsStatement` concerns a scheme \(Y\) over an
algebraically closed field \(k\) and a commutative group scheme \(G\) over
\(Y\). It asserts that `FiniteEtaleSections Y G` implies
`HasLocallyConstantSections Y G`. The first predicate is defined in
`Langlands.Ngo.Hitchin.NormalizedPicard`, the second in
`Langlands.Ngo.Hitchin.PicardReductionCover`.

* `FiniteEtaleSections Y G` gives a finite étale commutative group \(F\) over
  \(k\) and group isomorphisms between the sections of \(G\) on
  \(Y \times_k S\) and \(F(S)\), natural in the scheme \(S\) over \(k\).
* `HasLocallyConstantSections Y G` asks the following for every scheme \(T\)
  over \(k\) and every section \(g\) of \(G\) on \(Y \times_k T\). A sieve on
  \(T\) is an fppf covering sieve if it contains every arrow \(f : S \to T\)
  along which \(g\) pulls back to the pullback, along \(S \to
  \operatorname{Spec} k\), of a section of \(G\) on \(Y\).

The file states the implication and does not prove it. The mathematical
argument is as follows. Since \(k\) is algebraically closed, the finite étale
scheme \(F\) is a finite disjoint union of rational points \(y\). The point
\(e_T(g) \in F(T)\) decomposes \(T\) into the open and closed preimages
\(T_y\) of these points. On \(T_y\) the point \(e_T(g)\) factors through
\(y\). Let \(c_y\) be the section of \(G\) on \(Y\) with \(e(c_y) = y\). By
naturality, the pullback of \(c_y\) to \(Y \times_k T_y\) and the restriction
of \(g\) have the same image under \(e_{T_y}\). Since \(e_{T_y}\) is
injective, they are equal. The inclusions \(T_y \to T\) are therefore in the
sieve. They form a Zariski cover, so the sieve is an fppf covering sieve.

In Lemma 4.8.4, the sections of \(J^\flat_a\) are the automorphisms of every
\(J^\flat_a\)-torsor, and the Deligne–Mumford property says that they form
the finite étale group \(T^{\widetilde W_a}\). The statement above gives this
property the form of local constancy of sections. That is the form in which
`PicardReductionCoverStatement` uses it.
