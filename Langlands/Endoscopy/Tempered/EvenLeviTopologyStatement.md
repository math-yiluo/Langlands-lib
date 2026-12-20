# Continuous Levi coordinates for even special orthogonal groups

Let \(F\) be a finite extension of \(\mathbb Q_p\), \(m\geq 0\) and
\(d\in F^\times\). Use `MatrixModel.points m d` in its
\((2m+2)\)-dimensional defining representation. The target of each
coordinate map is the Levi subgroup `M` of `standardParabolic F s` with
the subspace topology.

`EvenLeviTopologyStatement` asserts the existence of the following
isomorphisms of topological groups, including continuity of the inverses.
Write \(c\) for the cuts and \(l\) for their last endpoint, with \(l=0\)
for the empty set.

* If the flag has no wing or \(l=m\), the source is the product of
  `c.Blocks F.Carrier` with `points (m - l) d`. The former is a product
  of general linear groups of the successive block widths.
  `IsEvenBlockChart` specifies every matrix entry by `c.blockAction`.
  The smaller special orthogonal group is written in matrix coordinates
  via `Comparison.specialEquiv`. Thus the formula evaluates the action of
  its rational model \(h\) on each basis column, with the residual space
  inserted after the last cut.
* For either choice of \(r^2=d\) the flag with wing \(r\) also admits
  coordinates `c.finish.Blocks F.Carrier`. `IsEvenWingChart` specifies
  the entries by `c.wingAction r`, placing the pair of split axes in the
  block ending at \(m+1\). When \(l=m\), the last block has width one
  and both descriptions apply.

This is a topological refinement of `MatrixModel.BlockLeviProductStatement`
and `MatrixModel.WingLeviProductStatement`. Their entry formulas give
finite sums in the GL entries and inverse entries and in the entries of
the residual matrix. These are the coordinate formulas needed to establish
continuity. The topological requirement comes from the pullback of tests
in `LeviNormalizationStatement`, for the twisted character identity in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.10 p. 30 and §D.2 p. 181. The latter uses a connected Levi. No
compatibility of measures, Weyl lifts or packet labels is asserted here.
