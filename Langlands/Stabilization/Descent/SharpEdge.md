# Openness for the auxiliary torus

Given tori over a number field and arrows
\(X\xrightarrow{p} Y\xrightarrow{n} C\xleftarrow{g} B\), write
\(Q\) for the relative adelic group of \([B\to C]\) in `RelativeTori.pair`.
The intended specialization in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, VII.6.5(2) and VII.6.6, pp. 847–848, has
\(X=S\), \(Y=S_\sharp\), \(C=(1-\theta)(S)\) and \(B=S_{\rm sc}\).

* For surjective \(p\), `isOpenMap_localMap` proves that
  \(X(F_v)\to Y(F_v)\) is open at every place. Surjectivity of the scheme
  morphism gives smoothness in characteristic zero. At finite places the
  proof equips the completion with its nontrivial norm and transports
  smooth openness through the point evaluation homeomorphisms. At infinity
  it applies `Periodicity.open_at_infinite`. `map_ofPlace` identifies the
  insertion of a local image with the adelic image of the insertion by
  checking all local projections.
* `sharpEdge` is \(Y(\mathbb A_F)\to C(\mathbb A_F)\to Q\).
  For surjective \(n\) with geometrically connected fibres,
  `isOpenMap_sharpEdge` applies adelic smooth openness with connected
  fibres and then `ThreeTori.isOpenMap_classEdge`.

Thus the local map used for a finite set of places only needs surjectivity
of the underlying torus morphism. The global openness argument uses the
extra geometric connectedness hypothesis on the second arrow. These are
hypotheses on the displayed arrows, and the construction of those tori
from twisted group data lies outside this result.
