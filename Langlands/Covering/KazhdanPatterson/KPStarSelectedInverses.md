# Tensor factors of a star average with simultaneous local inverses

`WeilHilbertSymbol.kpStarSelectedInverses` starts with a compact-finite Eisenstein section, an adjacent swap, a conjugate inducing character with reciprocal root character, and a representative of the inverse lifted swap. The star average is assumed to factor into a joint selected function $\varphi$ and tails normalized at the identity. The selected finite measures give the integers mass one.

The theorem supplies a finite grid and factors with
\[
  \varphi(y)=\sum_{t\in\mathrm{grid}}\varphi(t)\prod_q e(t,q)(y_q).
\]
For each selected place $q$ a single open dense set works for all the factors $e(t,q)$ in `IsKPSelectedLocalInverse`, including those indexed outside the grid. The denominators use the canonical real data and the given complex presentations, then their inverses. This gives the local hypotheses for `kpSelectedInverseTensor`.

The proof writes the adjacent indices as `k.castSucc` and `k.succ`. It projects the lifted representative using the rational splitting, then applies `kpSectionAverageSelectedTensor` to get interpolation factors in the respective slice spans. At finite places the linear equivalence in `kpFactorizableSectionsStatement_holds` puts the average in the star-induced space, so `kpFiniteSelectedInverse` applies on the whole parameter space. At infinite places `kpStarCompactFinite` gives smooth induction from the power center, genuineness and compact finiteness. The adelic projection is a surjective local homeomorphism of topological groups, hence a quotient map with discrete kernel and therefore a covering map. These facts give `kpArchimedeanSelectedInverse` on the entire slice span at each infinite place.
