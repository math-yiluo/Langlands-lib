# Detecting cuspidality on the regular elliptic locus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.1, p. 57, defines the cuspidal subspace by vanishing of
proper constant terms. The proof in I.4.2, p. 78, uses vanishing near
nonelliptic semisimple points. The result here concerns evaluations
at regular points only. It allows the source of the cuspidal
comparison in I.4.12, p. 97, to be described independently of the
particular list of proper Levi charts.

`SourceSpace.elliptic` is a subspace of the orbital quotient. A class
belongs if each regular evaluation with nonzero value is at a point
where every rational cocharacter fixed by the twisted adjoint action
is central (`EllipticAt`). This condition concerns the orbital values
of a class, with no support requirement on a test function representing it.

`SourceSpace.LeviCover` requires every chart in the list to be proper.
For each noncentral rational cocharacter fixed by some twisted point,
the list must contain a chart defined by a rational conjugate of that
cocharacter. There is no uniqueness or ordering requirement.

* By `LeviCoordinates.exists_defining` a chart has a defining
  cocharacter. It is fixed at every point of the chart by
  `mem_chart_iff`. Centrality would make its centralizer the whole
  group, contradicting properness. Thus such points are nonelliptic.
* At a nonelliptic regular point, choose a fixed noncentral cocharacter.
  The cover supplies a chart and a rational conjugation.
  `LeviCoordinates.meets_of_fixed` applies `mem_chart_iff` to the moved
  point, transports the ambient regular model and uses semisimple
  descent to obtain regularity inside the chart. This proves
  `LeviCover.meets` on the common regular locus.
* `LeviCover.kernel_eq` uses the row laws, semisimple descent and
  coherent source measures. If every listed constant term vanishes,
  the common evaluation formula and the invertible character factor
  in `Source.eval_conj` force zero evaluation at every such
  nonelliptic point. In reverse, the first observation gives zero
  on every common regular row of a proper chart. Separation gives
  the zero constant term.

`LocalFamily.cuspidal_eq_elliptic` applies this equality to the diagram
of a family with a Levi cover. At a representative of a tower,
`SourceCharts.leviCover` obtains the required hypotheses from
`proper` and `complete`. Hence `SourceCharts.jointKernel_eq` gives
the same criterion for the deeper kernel before Weyl invariants,
assuming coherence on the intermediate Levi. No existence of
transfer is required.
