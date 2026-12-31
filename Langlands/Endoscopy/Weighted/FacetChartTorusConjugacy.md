# Rational comparison with the chart torus

Let \(M\) be a chart, \(G=M.G\), \(K=F^{\mathrm{sep}}\), and let
\(j:l\hookrightarrow K\) be an \(F\)-embedding. The homomorphism
`Chart.splittingPoint` sends a section in \(G_l(l)\) to its geometric point
in \(G(K)\). It converts the section to an affine point, uses the base change
equivalence to obtain a point of \(G\) over \(l\), then applies \(j\).
It is injective by `FieldPoints.affineMap_injective` and injectivity of
the two equivalences.

This comparison is useful for `FacetTameToralLatticeStatement`. An apartment
over the splitting field comes with a maximal split torus, whereas the chart
describes directions using its own geometric torus and character labels.
`Chart.RationalOver.torusConjugacy` relates these descriptions on points.
Assume `M.RationalOver j`, `M.Realizes t`, `WaldspurgerGood N (ringChar k)`
and \(\operatorname{rank}_{\mathbb Z}D.X\le N\). For any maximal split torus
\(i:T\to G_l\), there is one \(h\in G_l(l)\) with both properties below.

* A point \(g\in G_l(l)\) lies in \(h\,i(T(l))\,h^{-1}\) exactly when
  `M.splittingPoint j g` lies in the image of `M.point`.
* For every integral linear form \(w\) on \(D.X\), some cocharacter
  \(\nu\) of \(T\) realizes the chart direction \(w\). For every \(a\in l^\times\),
  the geometric point of \(h\,i(\nu(a))\,h^{-1}\) equals
  `M.point (M.directionPoint w (Units.map j.toMonoidHom a))`.

## Proof

`Chart.RationalOver.torus` gives the action on labelled character values
of automorphisms fixing \(j(l)\). From this rule `Chart.exists_matchesTorus`
provides a split pinning over \(l\) whose torus \(U\) has the matching
labels. `MatchesTorus` gives the forward inclusion for \(U(l)\), together
with the character values after applying \(j\).

For the converse, suppose the geometric point of \(g\) equals `M.point b`.
It is fixed by every automorphism over \(j(l)\). Since `M.point` is injective,
the Galois rule fixes each labelled character value at \(b\).
`descend_values` uses the fixed field theorem to lift these values to
\(l^\times\). Injectivity of \(j\) preserves the relations among the values,
giving an additive map to `Additive` of \(l^\times\). The labels identify
its domain with the character lattice of \(U\).
`exists_torus_characterValue_eq` realizes the map by a point of \(U(l)\).
Matching and separation by characters recover \(b\), and injectivity of
`splittingPoint` recovers \(g\).

For the second property, the perfect lattice pairing on \(U\) realizes
\(w\) in the chosen labels by a cocharacter of \(U\). Evaluation at \(a\)
has character values \(a^{w(\chi)}\), so matching and separation identify
the geometric point with the desired direction. Finally,
`maximalSplitTorusConjugacy` supplies \(h\) and an isomorphism \(T\simeq U\)
intertwining conjugation by \(h\) and the two inclusions. Its inverse transports
both points and cocharacters back to \(T\).
